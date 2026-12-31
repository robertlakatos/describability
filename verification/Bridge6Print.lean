import Bridge6Numbering

/-!
# Printing programs on the universal machine of `Challenge6.lean`

For every partial computable f there is a register program that prints the string f(j) on the input 1…1 (j ones)
(`exists_printer`). The universal machine imitates it with a description of length j + constant. This is what the proof
of Theorem 3 needs.
-/

open Part6
open Nat.Partrec (Code)

namespace Machine6

/-- From the state σ the loop stops, having printed `out`. -/
def Loop.Prints (W : Loop) (X : ℕ → ℕ) (inp : List Bool) (σ : ℕ) (out : List Bool) : Prop :=
  ∃ k, (∀ j < k, W.act (W.after X inp σ j).1 ≠ 0) ∧ W.act (W.after X inp σ k).1 = 0 ∧ out = (W.after X inp σ k).2

/-- The rounds after the first one are the rounds from the next state. -/
theorem Loop.after_succ (W : Loop) (X : ℕ → ℕ) (inp : List Bool) (σ k : ℕ) : W.after X inp σ (k + 1) =
    ((W.after X inp (W.next X inp σ) k).1, emit (W.act σ) ++ (W.after X inp (W.next X inp σ) k).2) := by
  induction k with
  | zero => simp [Loop.after]
  | succ k ih => rw [Loop.after, ih]; simp [Loop.after]

#print axioms Machine6.Loop.after_succ

/-- One round. -/
theorem Loop.Prints.step {W : Loop} {X : ℕ → ℕ} {inp out : List Bool} {σ : ℕ} (ha : W.act σ ≠ 0)
    (h : W.Prints X inp (W.next X inp σ) out) : W.Prints X inp σ (emit (W.act σ) ++ out) := by
  obtain ⟨k, h1, h2, rfl⟩ := h
  refine ⟨k + 1, fun j hj => ?_, by rw [Loop.after_succ]; exact h2, by rw [Loop.after_succ]⟩
  cases j with
  | zero => exact ha
  | succ j => rw [Loop.after_succ]; exact h1 j (by omega)

#print axioms Machine6.Loop.Prints.step

/-- The phase and the two numbers in a state. -/
def ph (σ : ℕ) : ℕ × ℕ × ℕ := (σ.unpair.1, σ.unpair.2.unpair.1, σ.unpair.2.unpair.2)

/-- A state. -/
def st3 (a b c : ℕ) : ℕ := Nat.pair a (Nat.pair b c)

/-- The parts of a state. -/
@[simp] theorem ph_st3 (a b c : ℕ) : ph (st3 a b c) = (a, b, c) := by simp [ph, st3]

#print axioms Machine6.ph_st3

/-- Reading a state is primitive recursive. -/
theorem primrec_ph : Primrec ph := by
  have h := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  exact (Primrec.fst.comp Primrec.unpair).pair ((Primrec.fst.comp h).pair (Primrec.snd.comp h))

#print axioms Machine6.primrec_ph

/-- Making a state is primitive recursive. -/
theorem primrec_st3 {α : Type*} [Primcodable α] {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun x => st3 (f x) (g x) (h x) :=
  Primrec₂.natPair.comp hf (Primrec₂.natPair.comp hg hh)

#print axioms Machine6.primrec_st3

/-- The string with a given number. -/
def strOf (n : ℕ) : List Bool := (Encodable.decode (α := List Bool) n).getD []

/-- It is primitive recursive. -/
theorem primrec_strOf : Primrec strOf := Primrec.option_getD.comp Primrec.decode (.const [])

#print axioms Machine6.primrec_strOf

/-- The loop that prints the string whose number is the value of c at the number of ones in the input.
Phase 0: counting the ones. Phase 1: looking for the end of the computation. Phase 2: printing. -/
def loopP (c : Code) : Loop where
  init _ _ := st3 0 0 0
  act σ := if (ph σ).1 = 2 then (if (ph σ).2.2 < (strOf (ph σ).2.1).length then
    (if (strOf (ph σ).2.1).getD (ph σ).2.2 false = true then 2 else 1) else 0) else 3
  idx σ := (ph σ).2.1
  ora _ := 0
  step σ p := if (ph σ).1 = 0 then (if p.1 = 1 then st3 0 ((ph σ).2.1 + 1) 0 else st3 1 (ph σ).2.1 0)
    else if (ph σ).1 = 1 then ((Code.evaln (ph σ).2.2 c (ph σ).2.1).map fun v => st3 2 v 0).getD
      (st3 1 (ph σ).2.1 ((ph σ).2.2 + 1))
    else st3 2 (ph σ).2.1 ((ph σ).2.2 + 1)
  res _ := 0
  init_prim := .const _
  act_prim := by
    have h1 := Primrec.fst.comp primrec_ph
    have h2 := Primrec.fst.comp (Primrec.snd.comp primrec_ph)
    have h3 := Primrec.snd.comp (Primrec.snd.comp primrec_ph)
    exact .ite (Primrec.eq.comp h1 (.const 2)) (.ite (Primrec.nat_lt.comp h3 (Primrec.list_length.comp
      (primrec_strOf.comp h2))) (.ite (Primrec.eq.comp ((Primrec.list_getD false).comp (primrec_strOf.comp h2) h3)
        (.const true)) (.const 2) (.const 1)) (.const 0)) (.const 3)
  idx_prim := Primrec.fst.comp (Primrec.snd.comp primrec_ph)
  ora_prim := .const 0
  step_prim := by
    have h := primrec_ph.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have h1 := Primrec.fst.comp h
    have h2 := Primrec.fst.comp (Primrec.snd.comp h)
    have h3 := Primrec.snd.comp (Primrec.snd.comp h)
    refine .ite (Primrec.eq.comp h1 (.const 0)) (.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 1))
      (primrec_st3 (.const 0) (Primrec.succ.comp h2) (.const 0)) (primrec_st3 (.const 1) h2 (.const 0)))
      (.ite (Primrec.eq.comp h1 (.const 1)) (Primrec.option_getD.comp (Primrec.option_map
        (Code.primrec_evaln.comp ((h3.pair (.const c)).pair h2)) (primrec_st3 (.const 2) Primrec.snd (.const 0)))
          (primrec_st3 (.const 1) h2 (Primrec.succ.comp h3)))
      (primrec_st3 (.const 2) h2 (Primrec.succ.comp h3)))
  res_prim := .const 0

/-- Phase 2 prints the rest of the string. -/
theorem prints_two (c : Code) (X : ℕ → ℕ) (inp x : List Bool) (d : ℕ) : ∀ i, i + d = x.length →
    (loopP c).Prints X inp (st3 2 (Encodable.encode x) i) (x.drop i) := by
  have hx : strOf (Encodable.encode x) = x := by simp [strOf]
  induction d with
  | zero =>
    intro i hi
    exact ⟨0, fun j hj => absurd hj (by omega), by simp [Loop.after, loopP, hx, show ¬ i < x.length by omega],
      by simp [Loop.after, show x.length ≤ i by omega]⟩
  | succ d ih =>
    intro i hi
    have hlt : i < x.length := by omega
    have hact : (loopP c).act (st3 2 (Encodable.encode x) i) = if x[i] = true then 2 else 1 := by
      simp [loopP, hx, hlt]
    have h := Loop.Prints.step (W := loopP c) (X := X) (inp := inp) (σ := st3 2 (Encodable.encode x) i)
      (by rw [hact]; split_ifs <;> omega) (out := x.drop (i + 1)) (by
        have : (loopP c).next X inp (st3 2 (Encodable.encode x) i) = st3 2 (Encodable.encode x) (i + 1) := by
          simp [Loop.next, loopP]
        rw [this]
        exact ih (i + 1) (by omega))
    rw [hact] at h
    rw [List.drop_eq_getElem_cons hlt]
    cases hb : x[i] <;> simpa [hb, emit] using h

#print axioms Machine6.prints_two

/-- Phase 1 finds the value. -/
theorem prints_one (c : Code) (X : ℕ → ℕ) (inp x : List Bool) (j : ℕ) (hx : Encodable.encode x ∈ c.eval j) :
    (loopP c).Prints X inp (st3 1 j 0) x := by
  classical
  have hex : ∃ k, (Code.evaln k c j).isSome := by
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
    exact ⟨k, by rw [Option.mem_def.1 hk]; rfl⟩
  have key : ∀ d k, k + d = Nat.find hex → (loopP c).Prints X inp (st3 1 j k) x := by
    intro d
    induction d with
    | zero =>
      intro k hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (show (Code.evaln k c j).isSome by
        rw [show k = Nat.find hex by omega]; exact Nat.find_spec hex)
      obtain rfl : v = Encodable.encode x := Part.mem_unique (Code.evaln_sound hv) hx
      have h := Loop.Prints.step (W := loopP c) (X := X) (inp := inp) (σ := st3 1 j k) (by simp [loopP]) (out := x) (by
        have : (loopP c).next X inp (st3 1 j k) = st3 2 (Encodable.encode x) 0 := by simp [Loop.next, loopP, hv]
        rw [this]
        simpa using prints_two c X inp x x.length 0 (by omega))
      simpa [loopP, emit] using h
    | succ d ih =>
      intro k hk
      have hn : Code.evaln k c j = none := by
        simpa using Nat.find_min hex (show k < Nat.find hex by omega)
      have h := Loop.Prints.step (W := loopP c) (X := X) (inp := inp) (σ := st3 1 j k) (by simp [loopP]) (out := x) (by
        have : (loopP c).next X inp (st3 1 j k) = st3 1 j (k + 1) := by simp [Loop.next, loopP, hn]
        rw [this]
        exact ih (k + 1) (by omega))
      simpa [loopP, emit] using h
  exact key (Nat.find hex) 0 (by omega)

#print axioms Machine6.prints_one

/-- Phase 0 counts the ones. -/
theorem prints_zero (c : Code) (X : ℕ → ℕ) (x : List Bool) (j : ℕ) (hx : Encodable.encode x ∈ c.eval j) (d : ℕ) :
    ∀ i, i + d = j → (loopP c).Prints X (List.replicate j true) (st3 0 i 0) x := by
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = j := by omega
    have h := Loop.Prints.step (W := loopP c) (X := X) (inp := List.replicate i true) (σ := st3 0 i 0) (by simp [loopP])
      (out := x) (by
        have : (loopP c).next X (List.replicate i true) (st3 0 i 0) = st3 1 i 0 := by simp [Loop.next, loopP]
        rw [this]
        exact prints_one c X _ x i hx)
    simpa [loopP, emit] using h
  | succ d ih =>
    intro i hi
    have h := Loop.Prints.step (W := loopP c) (X := X) (inp := List.replicate j true) (σ := st3 0 i 0) (by simp [loopP])
      (out := x) (by
        have : (loopP c).next X (List.replicate j true) (st3 0 i 0) = st3 0 (i + 1) 0 := by
          simp [Loop.next, loopP, List.getD_eq_getElem?_getD, show i < j by omega]
        rw [this]
        exact ih (i + 1) (by omega))
    simpa [loopP, emit] using h

#print axioms Machine6.prints_zero

/-- For a partial computable f there is a program that prints f(j) on the input of j ones. -/
theorem exists_printer {f : ℕ →. List Bool} (hf : Partrec f) : ∃ P : RegisterProgram, ∀ j x, x ∈ f j →
    ∃ fuel st, runRegisterMachineFuel (fun _ => some 0) fuel P
      (initialRegisterMachineState (List.replicate j true) 0) = some st ∧ st.output = x := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (hf.map (Computable.encode.comp Computable.snd).to₂))
  obtain ⟨fix, h⟩ := exists_prog_iff (loopP c)
  refine ⟨prog fix 0, fun j x hx => ?_⟩
  obtain ⟨k, h1, h2, h3⟩ := prints_zero c (fun _ => 0) x j (by rw [hc]; exact Part.mem_map _ hx) j 0 (by omega)
  obtain ⟨g, s, hs, -, ho⟩ := (h (fun _ => 0) 0 (List.replicate j true) 0 _ x).2 ⟨k, h1, h2, rfl, h3⟩
  exact ⟨g, s, hs, ho⟩

#print axioms Machine6.exists_printer

/-- The universal machine decodes what `encodeUniversalBinaryProgram` encodes. -/
theorem decode_encode (P : RegisterProgram) (input : BinaryProgram) :
    decodeUniversalBinaryProgram (encodeUniversalBinaryProgram P input) = (P, input) := by
  have h1 : ∀ n, List.takeWhile id (List.replicate n true ++ [false] ++ input) = List.replicate n true := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa [List.replicate_succ] using ih
  have h2 : ∀ n, List.drop (n + 1) (List.replicate n true ++ [false] ++ input) = input := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa [List.replicate_succ] using ih
  simp only [decodeUniversalBinaryProgram, encodeUniversalBinaryProgram, h1, List.length_replicate, h2,
    programAt_encode]

#print axioms Machine6.decode_encode

/-- The universal machine imitates every program. -/
theorem simulates (P : RegisterProgram) (input : BinaryProgram) (fuel : ℕ) :
    universalBinaryMachine (encodeUniversalBinaryProgram P input) fuel =
      (runRegisterMachineFuel (fun _ => some 0) fuel P
        (initialRegisterMachineState input 0)).map RegisterMachineState.output := by
  rw [universalBinaryMachine, decode_encode]

#print axioms Machine6.simulates

/-- What a program prints, its description prints on the universal machine. -/
theorem printed_of_run {P : RegisterProgram} {input : BinaryProgram} {x : List Bool} (h : ∃ fuel st,
    runRegisterMachineFuel (fun _ => some 0) fuel P (initialRegisterMachineState input 0) = some st ∧ st.output = x) :
    UniversalMachinePrints (encodeUniversalBinaryProgram P input) x := by
  obtain ⟨f, s, hs, rfl⟩ := h
  exact ⟨f, by rw [simulates, hs]; rfl⟩

#print axioms Machine6.printed_of_run

/-- The empty description prints nothing. -/
theorem not_prints_nil (x : List Bool) : ¬ UniversalMachinePrints [] x := by
  rintro ⟨f, hf⟩
  have h : registerProgramAt 0 = [] := programAt_encode []
  have h1 : ∀ s, runRegisterMachineFuel (fun _ => some 0) f [] s = none := fun s => by
    cases f with
    | zero => rfl
    | succ f => simp [runRegisterMachineFuel]
  simp [universalBinaryMachine, decodeUniversalBinaryProgram, h, h1] at hf

#print axioms Machine6.not_prints_nil

end Machine6
