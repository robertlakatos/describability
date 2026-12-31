import Bridge6Berry
import Bridge6Cor15

/-!
# The notions of `Challenge6.lean` are not empty

An example for every structure, and for every property something that has it and something that does not.
-/

open Describability
open Part6

namespace NonVacuity6

/-- Every structure of the file has an instance; the formal system proves something. -/
theorem structures_nonempty : Nonempty RegisterMachineState ∧ Nonempty KleeneNotationSystem ∧
    ∃ F : ComplexityFormalSystem, ∃ x m, F.provesGreater x m :=
  ⟨⟨initialRegisterMachineState [] 0⟩, ⟨universalKleeneNotationSystem⟩, Bridge6.oneTheorem, [], 0, rfl, rfl⟩

#print axioms NonVacuity6.structures_nonempty

/-- The interpreter: reading a bit of the input and printing it. -/
theorem run_example : (runRegisterMachineFuel (fun _ => some 0) 3
    [.readInput 0 1 1, .emitRegister 1 2, .halt] (initialRegisterMachineState [true] 0)).map RegisterMachineState.output =
      some [true] := rfl

#print axioms NonVacuity6.run_example

/-- The program `halt` computes the identity; the empty program computes nothing. -/
theorem phi_examples : (∃ e, ∀ n v, PhiComputes e n v ↔ v = n) ∧ ∃ e, ∀ n v, ¬ PhiComputes e n v := by
  constructor
  · refine ⟨Encodable.encode ([.halt] : RegisterProgram), fun n v => ?_⟩
    have h : PhiComputes (Encodable.encode ([.halt] : RegisterProgram)) n n :=
      ⟨1, _, by rw [Machine6.programAt_encode]; rfl, rfl⟩
    exact ⟨fun h' => Machine6.phi_unique h' h, fun e => e ▸ h⟩
  · refine ⟨Encodable.encode ([] : RegisterProgram), fun n v => ?_⟩
    rintro ⟨f, s, hs, -⟩
    rw [Machine6.programAt_encode] at hs
    cases f <;> simp [runRegisterMachineFuel] at hs

#print axioms NonVacuity6.phi_examples

/-- Every string is printed by some description, and none by the empty one. -/
theorem prints_examples (x : List Bool) : (∃ p, UniversalMachinePrints p x) ∧ ¬ UniversalMachinePrints [] x :=
  ⟨let ⟨_, p, _, h⟩ := exists_universal_program_for_string x; ⟨p, h⟩, Machine6.not_prints_nil x⟩

#print axioms NonVacuity6.prints_examples

/-- KC is positive and unbounded. -/
theorem kc_examples : (∀ x, 0 < KC x) ∧ ∀ c, ∃ x, c < KC x := by
  classical
  refine ⟨Bridge6.kc_pos, fun c => ?_⟩
  by_contra hcon
  push Not at hcon
  -- otherwise finitely many descriptions print all strings
  choose p hp hx using fun x : List Bool => (Nat.find_spec (exists_universal_program_for_string x) :
    ∃ p : BinaryProgram, p.length = KC x ∧ UniversalMachinePrints p x)
  have hinj : Function.Injective p := by
    intro x y hxy
    obtain ⟨f, hf⟩ := hx x
    obtain ⟨g, hg⟩ := hx y
    rw [hxy] at hf
    have mono : ∀ a b z, universalBinaryMachine (p y) a = some z → universalBinaryMachine (p y) (a + b) = some z := by
      intro a b z hz
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact Option.map_eq_some_iff.2 ⟨s, Machine6.run_more _ _ a b _ s hs, rfl⟩
    have h1 := mono f g x hf
    have h2 := mono g f y hg
    rw [add_comm, h1] at h2
    exact Option.some.inj h2
  have hfin : (Set.range p).Finite :=
    (List.finite_length_le Bool c).subset (by rintro _ ⟨x, rfl⟩; exact (hp x).le.trans (hcon x))
  exact Set.infinite_range_of_injective hinj hfin

#print axioms NonVacuity6.kc_examples

/-- A Π¹₁-complete set is neither empty nor everything. -/
theorem complete_proper {A : Set ℕ} (hA : Pi11Complete A) : A.Nonempty ∧ ∃ n, n ∉ A := by
  have h : ∀ b : Bool, Pi11Definable {n : ℕ | b = true} := fun b => ⟨fun _ => !b, Computable.const _, fun a => by
    cases b <;> simp⟩
  obtain ⟨f, -, hf⟩ := hA.2 _ (h true)
  obtain ⟨g, -, hg⟩ := hA.2 _ (h false)
  exact ⟨⟨f 0, (hf 0).1 rfl⟩, g 0, fun h => Bool.noConfusion ((hg 0).2 h)⟩

#print axioms NonVacuity6.complete_proper

/-- W and its parts: some e is in W; some e is not the index of a total function with the values 0 and 1. -/
theorem w_examples : (∃ e, e ∈ Part6.W ∧ IsTotalBinaryIndex e ∧ RelationIsFieldSupported e) ∧ (∃ e, e ∉ Part6.W) ∧
    ∃ e, ¬ IsTotalBinaryIndex e := by
  obtain ⟨⟨e, he⟩, h⟩ := complete_proper Bridge6.complete_W
  obtain ⟨-, e', he'⟩ := phi_examples
  exact ⟨⟨e, he, he.1, he.2.1⟩, h, e', fun h => (h 0).elim (he' _ _) (he' _ _)⟩

#print axioms NonVacuity6.w_examples

/-- Kleene's O: 1 and 2 are notations, 0 is none; 1 <_O 2, and nothing is below 1. -/
theorem kleeneO_examples : 1 ∈ Part6.KleeneO ∧ 2 ∈ Part6.KleeneO ∧ 0 ∉ Part6.KleeneO ∧ KleeneOLess 1 2 ∧
    ∀ a, ¬ KleeneOLess a 1 := by
  refine ⟨(Machine6.kleeneO_iff 1).1.2 .one, (Machine6.kleeneO_iff 2).1.2 (.succ .one),
    fun h => Machine6.okg_ne_zero ((Machine6.kleeneO_iff 0).1.1 h) rfl,
    ((Machine6.kleeneO_iff 2).2 1).2 (.succLt .one), fun a h => ?_⟩
  have h1 := ((Machine6.kleeneO_iff 1).2 a).1 h
  have key : ∀ o x, Machine6.OKg PhiComputes o x → o = some a → x ≠ 1 := by
    intro o x hx ho
    cases hx with
    | one => cases ho
    | succ => cases ho
    | lim => cases ho
    | succLt h => simpa using Machine6.okg_ne_zero h
    | succLtTrans h => simpa using Machine6.okg_ne_zero h
    | limLt => omega
    | limLtTrans => omega
  exact key _ _ h1 rfl rfl

#print axioms NonVacuity6.kleeneO_examples

/-- The characteristic function of O has both values. -/
theorem characteristic_examples : Part6.KleeneOCharacteristic 1 = 1 ∧
    Part6.KleeneOCharacteristic 0 = 0 := by
  constructor
  · simp [Part6.KleeneOCharacteristic, kleeneO_examples.1]
  · simp [Part6.KleeneOCharacteristic, kleeneO_examples.2.2.1]

#print axioms NonVacuity6.characteristic_examples

/-- Some functions have a witness format that is effectively verifiable in the limit, others do not. -/
theorem limitFormat_examples : (∃ f, HasEffectivelyLimitWitnessFormat f) ∧ ∃ f, ¬ HasEffectivelyLimitWitnessFormat f := by
  obtain ⟨⟨f, -, hf, -⟩, g, -, hg, -⟩ := NonVacuity2c.formats_examples
  exact ⟨⟨f, hf⟩, g, hg⟩

#print axioms NonVacuity6.limitFormat_examples

end NonVacuity6
