import NonVacuity3

/-! Deliberately wrong variant of `spec_16_refutable`: refutation by a questioning judge is verification of H itself by an observer.
The variant is false (`Negative3.n03_spec_16_refutable`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_refutable {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningRefutesWithCertainty J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesWithCertainty M H) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M Hᶜ) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n03_spec_16_refutable : ¬ type_of% @spec_16_refutable := by
  intro h
  exact NonVacuity3.singleton_not_certain NonVacuity3.zero ((Bridge3.passiveCertainty_iff _).1
    ((h {NonVacuity3.zero}).1.1 (NonVacuity3.singleton_refutable _)))

#print axioms Negative3.n03_spec_16_refutable
