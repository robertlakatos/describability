import Bridge6Loop

/-!
# The numbering of the register programs is computable, and so is the interpreter

The specification numbers the programs by the instance `Encodable` that Lean derives for the instructions. Its decoding
is private in Mathlib, so its form is read off here from the definition (`decode_exact`): a number decodes to an
instruction only if it is the code of that instruction. From this follow the primitive recursive coding (`Primcodable`)
and a primitive recursive version `chk` of the interpreter, with an oracle.
-/

open Part6 Lean Meta Elab Tactic

namespace Machine6

/-! ## The derived coding of the instructions -/

/-- Unfolds the private decoding function in a hypothesis. -/
elab "unfold_decoding " h:ident : tactic => withMainContext do
  let fv ← getFVarId h
  let ty ← instantiateMVars (← fv.getType)
  let some c := ty.getUsedConstants.find? (fun n => (n.toString.splitOn "fromS").length > 1)
    | throwError "no decoding function in {ty}"
  let g ← (← getMainGoal).replaceLocalDeclDefEq fv (← deltaExpand ty (· == c))
  replaceMainGoal [g]

/-- A number is its own code. -/
theorem nat_exact {a b : ℕ} (h : Encodable.decode a = some b) : b = a := (Option.some.inj h).symm

#print axioms Machine6.nat_exact

/-- Only 0 and 1 are codes of a bit. -/
theorem bool_exact {a : ℕ} {b : Bool} (h : Encodable.decode a = some b) : Encodable.encode b = a := by
  match a, h with
  | 0, h => cases h; rfl
  | 1, h => cases h; rfl
  | _ + 2, h => simp [Encodable.decode_ge_two] at h

#print axioms Machine6.bool_exact

/-- A number decodes only to the instruction whose code it is. -/
theorem decode_exact {n : ℕ} {x : RegisterInstruction} (h : Encodable.decode n = some x) : Encodable.encode x = n := by
  unfold Encodable.decode instEncodableRegisterInstruction at h
  simp only [Encodable.ofLeftInjection] at h
  obtain ⟨s, hs, h'⟩ := Option.bind_eq_some_iff.1 h
  clear h
  have hn : Encodable.encode s = n := by
    cases Option.some.inj hs
    exact Equiv.apply_symm_apply _ _
  subst hn
  clear hs
  unfold_decoding h'
  split at h'
  · cases h'; rfl
  · split at h'
    · rename_i e; cases h'; cases nat_exact e; rfl
    · cases h'
  · split at h'
    · rename_i e1 e2; cases h'; cases nat_exact e1; cases nat_exact e2; rfl
    · cases h'
  · split at h'
    · rename_i e1 e2 e3; cases h'; cases nat_exact e1; cases nat_exact e2; cases nat_exact e3; rfl
    · cases h'
  · split at h'
    · rename_i e1 e2 e3; cases h'; cases nat_exact e1; cases nat_exact e2; cases nat_exact e3; rfl
    · cases h'
  · split at h'
    · rename_i e1 e2; cases h'; cases bool_exact e1; cases nat_exact e2; rfl
    · cases h'
  · split at h'
    · rename_i e1 e2; cases h'; cases nat_exact e1; cases nat_exact e2; rfl
    · cases h'
  · split at h'
    · rename_i e1 e2 e3; cases h'; cases nat_exact e1; cases nat_exact e2; cases nat_exact e3; rfl
    · cases h'
  · cases h'

#print axioms Machine6.decode_exact

/-- The code of a list of numbers in the derived coding: first element, rest. -/
def cn (a r : ℕ) : ℕ := Nat.pair (Nat.pair 0 a + 1) r

/-- The first element. -/
def hd (n : ℕ) : ℕ := (n.unpair.1 - 1).unpair.2

/-- The rest. -/
def tl (n : ℕ) : ℕ := n.unpair.2

@[simp] theorem hd_cn (a r : ℕ) : hd (cn a r) = a := by simp [hd, cn]

#print axioms Machine6.hd_cn

@[simp] theorem tl_cn (a r : ℕ) : tl (cn a r) = r := by simp [tl, cn]

#print axioms Machine6.tl_cn

/-- The codes of the instructions. -/
def code : RegisterInstruction → ℕ
  | .halt => cn 0 0
  | .jump t => cn 1 (cn t 0)
  | .increment r t => cn 2 (cn r (cn t 0))
  | .decrementJump r z t => cn 3 (cn r (cn z (cn t 0)))
  | .readInput i r t => cn 4 (cn i (cn r (cn t 0)))
  | .emitConstant b t => cn 5 (cn (Encodable.encode b) (cn t 0))
  | .emitRegister r t => cn 6 (cn r (cn t 0))
  | .readOracle i r t => cn 7 (cn i (cn r (cn t 0)))

/-- They are the derived ones. -/
theorem encode_eq (x : RegisterInstruction) : Encodable.encode x = code x := by cases x <;> rfl

#print axioms Machine6.encode_eq

/-- The instruction that a number would have to be the code of; for the check. -/
def recode (n : ℕ) : ℕ :=
  if hd n = 0 then cn 0 0
  else if hd n = 1 then cn 1 (cn (hd (tl n)) 0)
  else if hd n = 2 then cn 2 (cn (hd (tl n)) (cn (hd (tl (tl n))) 0))
  else if hd n = 3 then cn 3 (cn (hd (tl n)) (cn (hd (tl (tl n))) (cn (hd (tl (tl (tl n)))) 0)))
  else if hd n = 4 then cn 4 (cn (hd (tl n)) (cn (hd (tl (tl n))) (cn (hd (tl (tl (tl n)))) 0)))
  else if hd n = 5 then cn 5 (cn (if hd (tl n) = 0 then 0 else 1) (cn (hd (tl (tl n))) 0))
  else if hd n = 6 then cn 6 (cn (hd (tl n)) (cn (hd (tl (tl n))) 0))
  else if hd n = 7 then cn 7 (cn (hd (tl n)) (cn (hd (tl (tl n))) (cn (hd (tl (tl (tl n)))) 0)))
  else n + 1

/-- A number is a code exactly if the check succeeds. -/
theorem recode_iff (n : ℕ) : recode n = n ↔ ∃ x : RegisterInstruction, Encodable.encode x = n := by
  constructor
  · intro h
    unfold recode at h
    split_ifs at h with h0 h1 h2 h3 h4 h5 h5' h6 h7
    · exact ⟨.halt, (encode_eq _).trans h⟩
    · exact ⟨.jump _, (encode_eq _).trans h⟩
    · exact ⟨.increment _ _, (encode_eq _).trans h⟩
    · exact ⟨.decrementJump _ _ _, (encode_eq _).trans h⟩
    · exact ⟨.readInput _ _ _, (encode_eq _).trans h⟩
    · exact ⟨.emitConstant false (hd (tl (tl n))), (encode_eq _).trans h⟩
    · exact ⟨.emitConstant true (hd (tl (tl n))), (encode_eq _).trans h⟩
    · exact ⟨.emitRegister _ _, (encode_eq _).trans h⟩
    · exact ⟨.readOracle _ _ _, (encode_eq _).trans h⟩
    · omega
  · rintro ⟨x, rfl⟩
    rw [encode_eq]
    cases x with
    | emitConstant b t => cases b <;> simp [recode, code]
    | _ => simp [recode, code]

#print axioms Machine6.recode_iff

/-- The parts are primitive recursive. -/
theorem primrec_hd : Primrec hd := Primrec.snd.comp (Primrec.unpair.comp
  (Primrec.pred.comp (Primrec.fst.comp Primrec.unpair)))

#print axioms Machine6.primrec_hd

/-- The rest is primitive recursive. -/
theorem primrec_tl : Primrec tl := Primrec.snd.comp Primrec.unpair

#print axioms Machine6.primrec_tl

/-- Putting an element in front is primitive recursive. -/
theorem primrec_cn : Primrec₂ cn := Primrec₂.natPair.comp
  (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.fst)) Primrec.snd

#print axioms Machine6.primrec_cn

attribute [local irreducible] cn hd tl

/-- The check is primitive recursive. -/
theorem primrec_recode : Primrec recode := by
  have h0 := primrec_hd
  have h1 := primrec_hd.comp primrec_tl
  have h2 := primrec_hd.comp (primrec_tl.comp primrec_tl)
  have h3 := primrec_hd.comp (primrec_tl.comp (primrec_tl.comp primrec_tl))
  have c : ∀ k : ℕ, Primrec fun _ : ℕ => k := Primrec.const
  have t : ∀ k : ℕ, PrimrecPred fun n : ℕ => hd n = k := fun k => Primrec.eq.comp h0 (c k)
  have three : ∀ k, Primrec fun n => cn k (cn (hd (tl n)) (cn (hd (tl (tl n))) (cn (hd (tl (tl (tl n)))) 0))) :=
    fun k => primrec_cn.comp (c k) (primrec_cn.comp h1 (primrec_cn.comp h2 (primrec_cn.comp h3 (c 0))))
  have two : ∀ k, Primrec fun n => cn k (cn (hd (tl n)) (cn (hd (tl (tl n))) 0)) :=
    fun k => primrec_cn.comp (c k) (primrec_cn.comp h1 (primrec_cn.comp h2 (c 0)))
  exact .ite (t 0) (c _) <| .ite (t 1) (primrec_cn.comp (c 1) (primrec_cn.comp h1 (c 0))) <| .ite (t 2) (two 2) <|
    .ite (t 3) (three 3) <| .ite (t 4) (three 4) <| .ite (t 5) (primrec_cn.comp (c 5) (primrec_cn.comp
      (.ite (Primrec.eq.comp h1 (c 0)) (c 0) (c 1)) (primrec_cn.comp h2 (c 0)))) <|
    .ite (t 6) (two 6) <| .ite (t 7) (three 7) Primrec.succ

#print axioms Machine6.primrec_recode

/-- The derived coding of the instructions is primitive recursive. -/
instance : Primcodable RegisterInstruction where
  prim := by
    have h : Primrec fun n => if recode n = n then n + 1 else 0 :=
      .ite (Primrec.eq.comp primrec_recode Primrec.id) Primrec.succ (.const 0)
    refine (Primrec.nat_iff.1 h).of_eq fun n => ?_
    by_cases hn : recode n = n
    · obtain ⟨x, rfl⟩ := (recode_iff n).1 hn
      rw [ite_eq_left hn, Encodable.encodek]; rfl
    · rw [ite_eq_right hn]
      cases hd : (Encodable.decode n : Option RegisterInstruction) with
      | none => rfl
      | some x => exact absurd ((recode_iff n).2 ⟨x, decode_exact hd⟩) hn

/-! ## The interpreter on lists of registers -/

/-- Number of the kind of the instruction, and its parts. -/
def part (k : ℕ) (x : RegisterInstruction) : ℕ := hd (tl^[k] (Encodable.encode x))

/-- The parts are primitive recursive. -/
theorem primrec_part (k : ℕ) : Primrec (part k) := by
  refine primrec_hd.comp ?_
  induction k with
  | zero => exact Primrec.encode
  | succ k ih => simp only [Function.iterate_succ_apply']; exact primrec_tl.comp ih

#print axioms Machine6.primrec_part

/-- Reading a register from the list. -/
def rd (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- Writing a register into the list. -/
def wr (l : List ℕ) (i v : ℕ) : List ℕ :=
  (List.range (max l.length (i + 1))).map fun j => if j = i then v else rd l j

/-- What is read after writing. -/
theorem rd_wr (l : List ℕ) (i v j : ℕ) : rd (wr l i v) j = if j = i then v else rd l j := by
  by_cases h : j < max l.length (i + 1)
  · simp [rd, wr, h]
  · have h1 : j ≠ i := by omega
    have h2 : l.length ≤ j := by omega
    simp [rd, wr, h, h1, List.getElem?_eq_none h2]

#print axioms Machine6.rd_wr

/-- Reading is primitive recursive. -/
theorem primrec_rd : Primrec₂ rd := Primrec.list_getD 0

#print axioms Machine6.primrec_rd

/-- Writing is primitive recursive. -/
theorem primrec_wr : Primrec fun q : List ℕ × ℕ × ℕ => wr q.1 q.2.1 q.2.2 := by
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))) ?_
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (primrec_rd.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

#print axioms Machine6.primrec_wr

/-- One step on lists, with the oracle G g. The input is empty. -/
def stp {γ : Type} (G : γ → ℕ → Option ℕ) (p : γ × RegisterProgram) (c : ℕ × List ℕ) : Option (ℕ × List ℕ) :=
  (p.2[c.1]?).bind fun x =>
    if part 0 x = 0 then none
    else if part 0 x = 1 then some (part 1 x, c.2)
    else if part 0 x = 2 then some (part 2 x, wr c.2 (part 1 x) (rd c.2 (part 1 x) + 1))
    else if part 0 x = 3 then
      (if rd c.2 (part 1 x) = 0 then some (part 2 x, c.2)
        else some (part 3 x, wr c.2 (part 1 x) (rd c.2 (part 1 x) - 1)))
    else if part 0 x = 4 then some (part 3 x, wr c.2 (part 2 x) 0)
    else if part 0 x = 7 then (G p.1 (rd c.2 (part 1 x))).map fun v => (part 3 x, wr c.2 (part 2 x) v)
    else some (part 2 x, c.2)

/-- The list and the state of the machine agree. -/
def Rel (c : ℕ × List ℕ) (st : RegisterMachineState) : Prop :=
  c.1 = st.pc ∧ (∀ j, rd c.2 j = st.registers j) ∧ st.input = []

/-- Writing keeps the agreement of the registers. -/
theorem rel_wr {l : List ℕ} {ρ : ℕ → ℕ} (h : ∀ j, rd l j = ρ j) (i v : ℕ) (j : ℕ) :
    rd (wr l i v) j = updateRegister ρ i v j := by
  rw [rd_wr, upd_apply, h]

#print axioms Machine6.rel_wr

/-- The step on lists is the step of the machine. -/
theorem stp_rel {γ : Type} (G : γ → ℕ → Option ℕ) (g : γ) (P : RegisterProgram) {c st} (h : Rel c st) :
    (stp G (g, P) c = none ∧ nxt (G g) P st = none) ∨
      ∃ c' st', stp G (g, P) c = some c' ∧ nxt (G g) P st = some st' ∧ Rel c' st' := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold stp nxt
  rw [h1]
  cases hx : P[st.pc]? with
  | none => exact Or.inl ⟨by simp [hx], rfl⟩
  | some x =>
    simp only [hx, Option.bind_some]
    cases x with
    | halt => exact Or.inl ⟨by simp [part, encode_eq, code], rfl⟩
    | jump t => exact Or.inr ⟨(t, c.2), _, by simp [part, encode_eq, code], rfl, rfl, h2, h3⟩
    | increment r t =>
      exact Or.inr ⟨_, _, by simp [part, encode_eq, code]; rfl, rfl, rfl, by rw [h2]; exact rel_wr h2 _ _, h3⟩
    | decrementJump r z t =>
      by_cases h0 : st.registers r = 0
      · exact Or.inr ⟨(z, c.2), { st with pc := z }, by simp [part, encode_eq, code, h2, h0], by simp [h0], rfl, h2, h3⟩
      · exact Or.inr ⟨(t, wr c.2 r (st.registers r - 1)),
          { st with pc := t, registers := updateRegister st.registers r (st.registers r - 1) },
          by simp [part, encode_eq, code, h2, h0], by simp [h0], rfl, rel_wr h2 _ _, h3⟩
    | readInput i r t =>
      exact Or.inr ⟨_, _, by simp [part, encode_eq, code]; rfl, rfl, rfl, by simpa [h3] using rel_wr h2 r 0, h3⟩
    | emitConstant b t => exact Or.inr ⟨(t, c.2), _, by simp [part, encode_eq, code], rfl, rfl, h2, h3⟩
    | emitRegister r t => exact Or.inr ⟨(t, c.2), _, by simp [part, encode_eq, code], rfl, rfl, h2, h3⟩
    | readOracle i r t =>
      cases hG : G g (st.registers i) with
      | none => exact Or.inl ⟨by simp [part, encode_eq, code, h2, hG], by simp [hG]⟩
      | some v =>
        exact Or.inr ⟨(t, wr c.2 r v), { st with pc := t, registers := updateRegister st.registers r v },
          by simp [part, encode_eq, code, h2, hG], by simp [hG], rfl, rel_wr h2 _ _, h3⟩

#print axioms Machine6.stp_rel

/-- The register 0 of a halted machine. -/
def fin (P : RegisterProgram) (c : ℕ × List ℕ) : Option ℕ :=
  if P[c.1]? = some .halt then some (rd c.2 0) else none

/-- The result after exactly k steps, if the machine halts then. -/
def chk {γ : Type} (G : γ → ℕ → Option ℕ) (p : (γ × RegisterProgram) × ℕ) (k : ℕ) : Option ℕ :=
  ((fun o : Option (ℕ × List ℕ) => o.bind (stp G p.1))^[k] (some (0, [p.2]))).bind (fin p.1.2)

/-- The interpreter of the specification halts with v in register 0 exactly if `chk` finds v at some time. -/
theorem run_iff_chk {γ : Type} (G : γ → ℕ → Option ℕ) (g : γ) (P : RegisterProgram) (n v : ℕ) :
    (∃ fuel st, runRegisterMachineFuel (G g) fuel P (initialRegisterMachineState [] n) = some st ∧
      st.registers 0 = v) ↔ ∃ k, chk G ((g, P), n) k = some v := by
  have key : ∀ c st, Rel c st → ((∃ fuel r, runRegisterMachineFuel (G g) fuel P st = some r ∧ r.registers 0 = v) ↔
      ∃ k, ((fun o : Option (ℕ × List ℕ) => o.bind (stp G (g, P)))^[k] (some c)).bind (fin P) = some v) := by
    have hnone : ∀ k, (fun o : Option (ℕ × List ℕ) => o.bind (stp G (g, P)))^[k] none = none := fun k =>
      Function.iterate_fixed rfl k
    have hhalt : ∀ {c st}, Rel c st → P[st.pc]? = some .halt → stp G (g, P) c = none := by
      rintro c st h hh
      rcases stp_rel G g P h with ⟨h1, -⟩ | ⟨_, _, _, h2, _⟩
      · exact h1
      · exact absurd hh (not_halt_of_next h2)
    intro c st h
    constructor
    · rintro ⟨f, r, hf, hv⟩
      induction f generalizing c st with
      | zero => simp [runRegisterMachineFuel] at hf
      | succ f ih =>
        rw [run_succ] at hf
        split_ifs at hf with hh
        · cases hf
          exact ⟨0, by simp [fin, h.1, hh, h.2.1, hv]⟩
        · rcases stp_rel G g P h with ⟨-, h2⟩ | ⟨c', st', h1, h2, h3⟩
          · rw [h2] at hf; cases hf
          · rw [h2] at hf
            obtain ⟨k, hk⟩ := ih c' st' h3 hf
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simpa [h1] using hk⟩
    · rintro ⟨k, hk⟩
      induction k generalizing c st with
      | zero =>
        simp only [Function.iterate_zero, id, Option.bind_some, fin] at hk
        split_ifs at hk with hh
        rw [h.1] at hh
        exact ⟨1, st, by rw [run_succ, ite_eq_left hh], by rw [← h.2.1]; exact Option.some.inj hk⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        rcases stp_rel G g P h with ⟨h1, -⟩ | ⟨c', st', h1, h2, h3⟩
        · simp [h1, hnone] at hk
        · simp only [Option.bind_some, h1] at hk
          obtain ⟨f, r, hf, hv⟩ := ih c' st' h3 hk
          exact ⟨f + 1, r, by rw [run_succ, ite_eq_right (not_halt_of_next h2), h2]; exact hf, hv⟩
  refine key (0, [n]) _ ⟨rfl, fun j => ?_, rfl⟩
  cases j <;> simp [rd, initialRegisterMachineState]

#print axioms Machine6.run_iff_chk

attribute [local irreducible] part rd wr

/-- `chk` is primitive recursive if the oracle is. -/
theorem primrec_chk {γ : Type} [Primcodable γ] {G : γ → ℕ → Option ℕ} (hG : Primrec₂ G) : Primrec₂ (chk G) := by
  have hrd := primrec_rd
  have hwr := primrec_wr
  have hstp : Primrec₂ (stp G) := by
    refine Primrec.option_bind (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) ?_
    let A := ((γ × RegisterProgram) × (ℕ × List ℕ)) × RegisterInstruction
    have p : ∀ k, Primrec fun q : A => part k q.2 := fun k => (primrec_part k).comp Primrec.snd
    have r : Primrec fun q : A => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have r1 : Primrec fun q : A => rd q.1.2.2 (part 1 q.2) := hrd.comp r (p 1)
    have t : ∀ k : ℕ, PrimrecPred fun q : A => part 0 q.2 = k := fun k => Primrec.eq.comp (p 0) (.const k)
    refine .ite (t 0) (.const none) <| .ite (t 1) (Primrec.option_some.comp ((p 1).pair r)) <|
      .ite (t 2) (Primrec.option_some.comp ((p 2).pair (hwr.comp (r.pair ((p 1).pair (Primrec.succ.comp r1)))))) <|
      .ite (t 3) (.ite (Primrec.eq.comp r1 (.const 0)) (Primrec.option_some.comp ((p 2).pair r))
        (Primrec.option_some.comp ((p 3).pair (hwr.comp (r.pair ((p 1).pair (Primrec.pred.comp r1))))))) <|
      .ite (t 4) (Primrec.option_some.comp ((p 3).pair (hwr.comp (r.pair ((p 2).pair (.const 0)))))) <|
      .ite (t 7) ?_ (Primrec.option_some.comp ((p 2).pair r))
    refine Primrec.option_map (hG.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) r1) ?_
    exact ((p 3).comp Primrec.fst).pair (hwr.comp ((r.comp Primrec.fst).pair (((p 2).comp Primrec.fst).pair
      Primrec.snd)))
  have hfin : Primrec₂ fin := by
    refine Primrec.ite (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (.const _)) (Primrec.option_some.comp (hrd.comp (Primrec.snd.comp Primrec.snd) (.const 0))) (.const none)
  refine Primrec.option_bind (Primrec.nat_iterate Primrec.snd (Primrec.option_some.comp ((Primrec.const 0).pair
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (.const [])))) ?_) ?_
  · exact Primrec.option_bind Primrec.snd (hstp.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.snd)
  · exact hfin.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd

#print axioms Machine6.primrec_chk

/-- Decoding a program is primitive recursive. -/
theorem primrec_programAt : Primrec registerProgramAt :=
  Primrec.option_getD.comp Primrec.decode (.const [])

#print axioms Machine6.primrec_programAt

/-- Writing a number into a program (`prog`) is primitive recursive. -/
theorem primrec_prog (fix : RegisterProgram) : Primrec (prog fix) := by
  refine Primrec.list_append.comp (.const fix) (Primrec.list_append.comp (Primrec.list_map Primrec.list_range ?_)
    (.const _))
  refine Primrec.encode_iff.1 ?_
  simp only [encode_eq, code]
  exact primrec_cn.comp (.const 2) (primrec_cn.comp (.const 1) (primrec_cn.comp
    (Primrec.succ.comp (Primrec.nat_add.comp (.const _) Primrec.snd)) (.const 0)))

#print axioms Machine6.primrec_prog

/-- Different numbers give different programs. -/
theorem prog_injective (fix : RegisterProgram) : Function.Injective (prog fix) := fun a b h => by
  have := congrArg List.length h
  simpa [prog] using this

#print axioms Machine6.prog_injective

/-- The number of a program is decoded to that program. -/
theorem programAt_encode (P : RegisterProgram) : registerProgramAt (Encodable.encode P) = P := by
  simp [registerProgramAt]

#print axioms Machine6.programAt_encode

end Machine6
