import Mathlib

/-!
# Vacuity check for a specification

`#vacuity_lint M` goes through every definition, structure and theorem of the module `M` (without
an argument: of the current file) and reports an error if

* a definition whose value is a proposition or a set, or a propositional field of a structure, is
  `True` or `False` (everything or nothing), or `simp` turns it into that, also after the other
  definitions of the module have been unfolded;
* the statement of a theorem is `True`, or `simp` turns it into `True` or `False`;
* `trivial`, `rfl`, `simp`, or one of these after `intros`, or `intros; simp_all`, proves the
  statement of a theorem.

`trivial` also tries `decide`, so it proves true statements about finitely many cases. Such a
statement is not empty, but it has to be named: `#vacuity_lint M deciding t₁ t₂`. The names are
checked: each must be a theorem that `decide` proves, that `simp` and `rfl` do not prove, and that
is not constant.

This is a safety net, not a proof that the notions are right: see `NonVacuity.lean` for examples.
-/

open Lean Meta Elab Command

namespace SpecLint

/-- The propositions that say whether something is empty: the value of a proposition, or
membership in a set. The variables are already introduced. -/
def propsOf (e : Expr) : MetaM (Array (Expr × String)) := do
  let ty ← whnfR (← inferType e)
  if ty.isProp then return #[(e, "")]
  if ty.isAppOfArity ``Set 1 then
    withLocalDeclD `x ty.appArg! fun x => do
      let m ← mkAppM ``Membership.mem #[e, x]
      return #[(← mkForallFVars #[x] m, "the set is everything: "),
        (← mkForallFVars #[x] (mkNot m), "the set is empty: ")]
  else return #[]

/-- Run with a budget of its own; running out of it counts as failure. -/
def attempt {α : Type} (dflt : α) (x : MetaM α) : MetaM α :=
  tryCatchRuntimeEx (withCurrHeartbeats <| withOptions (maxHeartbeats.set · 100000) x)
    fun _ => return dflt

/-- `simp` with the default lemmas and with the given definitions unfolded. -/
def simpWith (unfold : Array Name) (e : Expr) : MetaM Expr := do
  let mut thms ← getSimpTheorems
  for n in unfold do
    thms ← thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  attempt e do return (← simp e ctx (simprocs := #[← Simp.getSimprocs])).1.expr

/-- Is `e` one of the two constant propositions, as written or after `simp`? -/
def constantProp (unfold : Array Name) (e : Expr) : MetaM (Option String) := do
  for (how, us) in [("simp", #[]), ("simp, definitions unfolded", unfold)] do
    let r ← simpWith us e
    if r.isTrue then return some s!"True ({how})"
    if r.isFalse then return some s!"False ({how})"
  return none

/-- Does the tactic close the goal `type`? -/
def closes (type : Expr) (tac : Syntax) : MetaM Bool := withoutModifyingState do
  let g ← mkFreshExprMVar type
  attempt false do
    let (gs, _) ← Elab.runTactic g.mvarId! tac
    return gs.isEmpty && !(← instantiateMVars g).hasSorry

/-- The declarations that a person wrote. -/
def written (env : Environment) (mod? : Option Name) : Array Name := Id.run do
  let names : Array Name := match mod? with
    | some m => match env.getModuleIdx? m with
      | some i => env.header.moduleData[i.toNat]!.constNames
      | none => #[]
    | none => env.constants.map₂.toList.toArray.map (·.1)
  names.filter fun n => !n.isInternalDetail && (env.find? n).any fun
    | .defnInfo _ => !env.isProjectionFn n
    | .thmInfo _ | .inductInfo _ | .axiomInfo _ => true
    | _ => false

/-- See the head of the file. -/
syntax "#vacuity_lint" (ppSpace ident)? (" deciding" (ppSpace ident)+)? : command

/-- The work of `#vacuity_lint`. -/
def run (m : Option Name) (listed : Array Name) : TermElabM Unit := do
  let env ← getEnv
  let all := (written env m).qsort Name.lt
  let tactics ← [("trivial", `(tactic| trivial)), ("rfl", `(tactic| rfl)), ("simp", `(tactic| simp)),
    ("intros; trivial", `(tactic| (intros; trivial))), ("intros; rfl", `(tactic| (intros; rfl))),
    ("intros; simp", `(tactic| (intros; simp))),
    ("intros; simp_all", `(tactic| (intros; simp_all)))].mapM fun (s, t) => return (s, ← t)
  let mut thms := #[]
  let mut defs := #[]
  for n in all do
    let c := (env.find? n).get!
    if ← isInstance n then continue
    let auto (p : Name) := (env.find? p).any fun c => c matches .inductInfo _ | .ctorInfo _
    if auto n.getPrefix then continue
    if c.isTheorem || c.isAxiom then thms := thms.push c else defs := defs.push c
  let unfold := defs.filterMap fun | .defnInfo d => some d.name | _ => none
  let mut found := #[]
  for c in defs do
    let ps ← match c with
      | .defnInfo d => lambdaTelescope d.value fun _ b => do
          forallTelescope (← inferType b) fun ys _ => do
            let b := (mkAppN b ys).headBeta
            (← propsOf b).filterMapM fun (p, s) => do
              let some r ← constantProp (unfold.erase c.name) p | return none
              -- for a set, only "everything" and "empty" are findings, not their negations
              return if s == "" || r.startsWith "True" then some (s ++ r) else none
      | .inductInfo i => do
          let some ctor := i.ctors.head? | pure #[s!"no constructor"]
          forallTelescope (← getConstInfo ctor).type fun xs _ => xs.filterMapM fun x => do
            let t ← inferType x
            unless ← isProp t do return none
            return (← constantProp unfold t).map (s!"field {← x.fvarId!.getUserName}: " ++ ·)
      | _ => pure #[]
    found := found ++ ps.map fun s => (c.name, s)
  for c in thms do
    if let some s ← constantProp #[] c.type then found := found.push (c.name, s)
    let byDecide := listed.contains c.name
    if byDecide && !(← closes c.type (← `(tactic| decide))) then
      found := found.push (c.name, "listed under `deciding`, but `decide` does not prove it")
    for (s, t) in tactics do
      if byDecide && (s == "trivial" || s == "intros; trivial") then continue
      if ← closes c.type t then found := found.push (c.name, s!"proved by `{s}`")
  for n in listed do
    unless thms.any (·.name == n) do found := found.push (n, "listed under `deciding`, no theorem")
  for (n, s) in found do logError m!"VACUOUS {n}: {s}"
  logInfo m!"VACUITY LINT: {defs.size} definitions, {thms.size} statements \
    ({listed.size} of them finite, proved by `decide`), {found.size} findings"
  logInfo m!"checked: {defs.map (·.name)}, {thms.map (·.name)}"

elab_rules : command
  | `(#vacuity_lint $[$m:ident]? deciding $ds:ident*) =>
    liftTermElabM <| run (m.map (·.getId)) (ds.map (·.getId))
  | `(#vacuity_lint $[$m:ident]?) => liftTermElabM <| run (m.map (·.getId)) #[]

end SpecLint
