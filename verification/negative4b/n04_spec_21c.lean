import NonVacuity4b

/-! Deliberately wrong variant of `spec_21c`: it speaks of K instead of ¬K.
The variant is false (`Negative4b.n04_spec_21c`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_21c (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∈ K := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n04_spec_21c : ¬ type_of% @spec_21c := by
  intro h
  exact MachineSide.K_not_effAlmostSure
    ((Bridge4b.spec_effAlmostSure_iff K).1 (h _ Negative.fair))

#print axioms Negative4b.n04_spec_21c
