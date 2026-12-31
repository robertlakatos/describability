import NonVacuity4b

/-!
# The hypotheses of `Challenge5a.lean` can be satisfied

`Challenge5a.lean` has no definitions of its own; those of `Challenge4b.lean` have examples in `NonVacuity4b.lean`,
among them functions with and without a randomized witness format. Here: the hypotheses of `spec_21d_thm9` hold
together, and so do those of `spec_21d_cor10`.
-/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

namespace NonVacuity5a

/-- The hypotheses of `spec_21d_thm9`: the complete, consistent extensions of PA (H4 of Proposition 12) are not
computable, there are some, and a computable judge verifies them with reliability 1. -/
theorem hyp_spec_21d_thm9 : ∃ (μ : Measure Behaviour) (H : Set Behaviour) (p : ℝ) (J : RandomizedMethod),
    IsFairCoinMeasure μ ∧ H.Nonempty ∧ ExcludesEveryMachine H ∧ 1 / 2 < p ∧
      ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p := by
  obtain ⟨J, hJ, hv⟩ := (Bridge4b.spec_effTwoSided_iff H4 1).2
    ((RandomJudge.effTwoSided_iff (by norm_num) le_rfl _).2
      (RandomJudge.effLimit_of_effRefutable H4_effSurelyRefutable))
  exact ⟨_, H4, 1, J, Negative.fair, H4_nonempty, (Bridge.spec_excludes_iff _).2 H4_excludes, by norm_num, hJ, hv⟩

#print axioms NonVacuity5a.hyp_spec_21d_thm9

/-- The hypotheses of `spec_21d_cor10`: a set with one element, which is not computable. -/
theorem hyp_spec_21d_cor10 : ∃ (μ : Measure Behaviour) (H : Set Behaviour),
    IsFairCoinMeasure μ ∧ H.Nonempty ∧ ExcludesEveryMachine H ∧ Cardinal.mk H < Cardinal.continuum := by
  obtain ⟨χ, hχ, -⟩ := Negative.exists_not_computable_ext []
  refine ⟨_, {χ}, Negative.fair, ⟨χ, rfl⟩, ?_, ?_⟩
  · rintro _ rfl; exact hχ
  · rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum

#print axioms NonVacuity5a.hyp_spec_21d_cor10

end NonVacuity5a
