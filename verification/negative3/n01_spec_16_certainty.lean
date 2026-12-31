import NonVacuity3

/-! Deliberately wrong variant of `spec_16_certainty`: a questioning judge reaches with certainty what an observer verifies in the limit.
The variant is false (`Negative3.n01_spec_16_certainty`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_certainty {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningVerifiesWithCertainty J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesInLimit M H) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningVerifiesWithCertainty J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M H) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n01_spec_16_certainty : ¬ type_of% @spec_16_certainty := by
  intro h
  exact NonVacuity3.certainty_examples.2.1 ((h K).1.2 NonVacuity3.limit_examples.2.2.1)

#print axioms Negative3.n01_spec_16_certainty
