import Describability
open Lean Elab Command

/-!
Axiom audit: walks over every declaration of the `Describability` namespace (theorems,
definitions, inductive types, automatically generated auxiliary constants) and reports an error
if any of them depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`
(for example on `sorryAx` or `Lean.ofReduceBool`).
-/

elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  let mut thms := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut seen : NameSet := {}
  for (n, ci) in env.constants.toList do
    unless (`Describability).isPrefixOf n do continue
    total := total + 1
    if ci matches .thmInfo _ then thms := thms + 1
    let axs ← liftCoreM <| Lean.collectAxioms n
    for a in axs do seen := seen.insert a
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"declarations: {total}, of which kernel-level theorems: {thms}"
  logInfo m!"axioms used: {seen.toList}"
  if bad.isEmpty then logInfo "FORBIDDEN AXIOMS: none" else
    for (n, e) in bad do logError m!"FORBIDDEN: {n} -> {e}"

#audit_axioms
