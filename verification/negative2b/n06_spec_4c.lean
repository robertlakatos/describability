import NonVacuity2b

/-! Deliberately wrong variant of `spec_4c`: the hypothesis that f is not computable is missing.
The variant is false (`Negative2b.n06_spec_4c`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_4c (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → Bool) :
    (¬ ∃ M : Method, VerifiesWithCertainty M (KK f)) ∧
    (∀ Φ : RandomBinaryMachine,
      μ {r | RandomMachineRealizesAbility Φ f r} = 0) := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n06_spec_4c : ¬ type_of% @spec_4c := by
  intro h
  have hc := NonVacuity2b.computable_const false
  have h0 := (h (coin half) Negative.fair fun _ => false).2 (Bridge2b.ignoring _ hc)
  exact (NonVacuity2b.positive_examples _ hc).1.ne' h0

#print axioms Negative2b.n06_spec_4c
