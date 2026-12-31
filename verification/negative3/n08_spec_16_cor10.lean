import NonVacuity3

/-! Deliberately wrong variant of `spec_16_cor10`: the hypothesis that H contains no computable element is missing.
The variant is false (`Negative3.n08_spec_16_cor10`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_cor10 (H : Set Behaviour) (hne : H.Nonempty)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    (¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ∧
    (¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n08_spec_16_cor10 : ¬ type_of% @spec_16_cor10 := by
  intro h
  exact (h {NonVacuity3.zero} (Set.singleton_nonempty _) (NonVacuity3.mk_singleton_lt _)).2
    NonVacuity3.zero_eff_refutable

#print axioms Negative3.n08_spec_16_cor10
