import NonVacuity5a

/-! Deliberately wrong variant of `spec_21d_cor10`: the condition that the hypothesis has fewer elements than the
continuum is dropped. The variant is false (`Negative5a.n02_spec_21d_cor10`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem Part5.spec_21d_cor10 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H) :
    ¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
      ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p := by
  sorry

/-- The variant is false: the complete, consistent extensions of PA are verified by a computable judge. -/
theorem Negative5a.n02_spec_21d_cor10 : ¬ type_of% @Part5.spec_21d_cor10 := by
  intro h
  obtain ⟨μ, H, p, J, hμ, hne, hex, hp, hJ, hv⟩ := NonVacuity5a.hyp_spec_21d_thm9
  exact h μ hμ H hne hex ⟨p, hp, J, hJ, hv⟩

#print axioms Negative5a.n02_spec_21d_cor10
