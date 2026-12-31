import NonVacuity2b

/-! Deliberately wrong variant of `spec_4b`: the hypothesis of positive probability is missing.
The variant is false (`Negative2b.n04_spec_4b`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_4b (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (Φ : RandomBinaryMachine) (x : Behaviour) :
    Computable x := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n04_spec_4b : ¬ type_of% @spec_4b := by
  intro h
  obtain ⟨x, hx⟩ := NonVacuity2b.exists_not_computable
  exact hx (h (coin half) Negative.fair NonVacuity2b.silent x)

#print axioms Negative2b.n04_spec_4b
