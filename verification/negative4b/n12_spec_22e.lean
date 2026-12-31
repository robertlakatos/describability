import NonVacuity4b

/-! Deliberately wrong variant of `spec_22e`: K, too, is verified with probability one.
The variant is false (`Negative4b.n12_spec_22e`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_22e (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        VerifiesWithReliability μ J K p) ↔ p ≤ 1 / 2) ∧
    (∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∈ K) ∧
    (∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∉ K) := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n12_spec_22e : ¬ type_of% @spec_22e := by
  intro h
  exact MachineSide.K_not_effAlmostSure ((Bridge4b.spec_effAlmostSure_iff K).1
    (h _ Negative.fair 1 (by norm_num) le_rfl).2.1)

#print axioms Negative4b.n12_spec_22e
