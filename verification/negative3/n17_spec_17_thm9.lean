import NonVacuity3

/-! Deliberately wrong variant of `spec_17_thm9`: the hypothesis that H contains no computable respondent is missing.
The variant is false (`Negative3.n17_spec_17_thm9`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17_thm9 (J : QuestioningJudge Bool)
    (H : Set (MemoryRespondent Bool)) (hne : H.Nonempty)
    (hcomputable : ComputableQuestioningJudge J)
    (htestable : MemoryQuestioningVerifiesInLimit J H ∨
      MemoryQuestioningVerifiesWithCertainty J Hᶜ) :
    Cardinal.continuum ≤ Cardinal.mk (MemoryAnswerSequences J.question H) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n17_spec_17_thm9 : ¬ type_of% @spec_17_thm9 := by
  intro h
  obtain ⟨M, hM, h0⟩ := Negative.refutable_zero
  have h := h (NonVacuity3.listener M) {σ | memoryAnswerSequence List.length σ ∈ KK fun _ => false}
    ((NonVacuity3.exists_respondent List.length fun _ => false).imp fun _ h => by simp [h, KK])
    ⟨Computable.list_length, hM.comp Describability.Interactive.computable_map_snd⟩
    (.inr fun σ => by
      simp only [NonVacuity3.listener_sees, ← Bridge.boolPrefix_eq_prefN]; exact h0 _)
  refine absurd (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_)
    (NonVacuity3.mk_singleton_lt fun _ => false)) (not_lt.2 h)
  rintro _ ⟨σ, hσ, rfl⟩
  exact funext hσ

#print axioms Negative3.n17_spec_17_thm9
