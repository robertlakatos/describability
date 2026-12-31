import NonVacuity3

/-! Deliberately wrong variant of `spec_16_limit`: for limit verification the judge need not be computable.
The variant is false (`Negative3.n02_spec_16_limit`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_limit {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningVerifiesInLimit J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesInLimit M H) ∧
    ((∃ J : QuestioningJudge A, QuestioningVerifiesInLimit J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesInLimit M H) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n02_spec_16_limit : ¬ type_of% @spec_16_limit := by
  intro h
  refine NonVacuity3.K_limit.2 ((Bridge3.effQuestioningLimit_iff K).2 ?_)
  rw [Describability.Interactive.intEffLimitVerifiable_iff, ← Bridge3.effPassiveLimit_iff]
  exact (h K).2.1 NonVacuity3.K_limit.1

#print axioms Negative3.n02_spec_16_limit
