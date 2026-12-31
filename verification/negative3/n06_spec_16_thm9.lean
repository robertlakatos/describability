import NonVacuity3

/-! Deliberately wrong variant of `spec_16_thm9`: the hypothesis that H contains no computable element is missing.
The variant is false (`Negative3.n06_spec_16_thm9`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_thm9 (H : Set Behaviour) (hne : H.Nonempty)
    (htestable : (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ∨
      (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H)) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- The variant is false. -/
theorem Negative3.n06_spec_16_thm9 : ¬ type_of% @spec_16_thm9 := by
  intro h
  exact absurd (NonVacuity3.mk_singleton_lt NonVacuity3.zero) (not_lt.2 (h _
    (Set.singleton_nonempty _) (.inr NonVacuity3.zero_eff_refutable)))

#print axioms Negative3.n06_spec_16_thm9
