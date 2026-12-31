import NonVacuity4b

/-! Deliberately wrong variant of `spec_22c`: the first part speaks of the opposite: “not computable from x” is verifiable in the limit.
The variant is false (`Negative4b.n09_spec_22c`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_22c (x : NatBehaviour) :
    (∃ M : Method, VerifiesInLimit M
      {ω : Behaviour | ¬ OracleComputableFrom x ω}) ∧
    ¬ RelVerifiesInLimit x {ω : Behaviour | OracleComputableFrom x ω} ∧
    ¬ RelVerifiesInLimit x {ω : Behaviour | ¬ OracleComputableFrom x ω} := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n09_spec_22c : ¬ type_of% @spec_22c := by
  intro h
  have h1 := (Bridge.spec_verifiableInLimit_iff _).1 (h fun _ => 0).1
  simp only [Bridge4b.spec_oracleComputableFrom_iff] at h1
  exact Oracle.thm2_relativized _ h1

#print axioms Negative4b.n09_spec_22c
