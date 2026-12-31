import NonVacuity2b

/-! Deliberately wrong variant of `spec_4b_converse`: every machine is said to produce the sequence, not some machine.
The variant is false (`Negative2b.n05_spec_4b_converse`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_4b_converse (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (x : Behaviour) :
    Computable x ↔ ∀ Φ : RandomBinaryMachine,
      RandomlyProducesWithPositiveProbability μ Φ x := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n05_spec_4b_converse : ¬ type_of% @spec_4b_converse := by
  intro h
  have hc := NonVacuity2b.computable_const false
  exact (NonVacuity2b.positive_examples _ hc).2
    ((h (coin half) Negative.fair _).1 hc NonVacuity2b.silent)

#print axioms Negative2b.n05_spec_4b_converse
