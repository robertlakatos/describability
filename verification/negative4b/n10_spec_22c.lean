import NonVacuity4b

/-! Deliberately wrong variant of `spec_22c`: the first part asks for a computable method.
The variant is false (`Negative4b.n10_spec_22c`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_22c (x : NatBehaviour) :
    (∃ M : Method, Computable M ∧ VerifiesInLimit M
      {ω : Behaviour | OracleComputableFrom x ω}) ∧
    ¬ RelVerifiesInLimit x {ω : Behaviour | OracleComputableFrom x ω} ∧
    ¬ RelVerifiesInLimit x {ω : Behaviour | ¬ OracleComputableFrom x ω} := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n10_spec_22c : ¬ type_of% @spec_22c := by
  intro h
  obtain ⟨⟨M, hM, hv⟩, h2, -⟩ := h fun _ => 0
  exact h2 ⟨M, (Bridge4b.spec_oracleComputableFrom_iff _ M).2 (Oracle.RecFn.of_computable _ hM), hv⟩

#print axioms Negative4b.n10_spec_22c
