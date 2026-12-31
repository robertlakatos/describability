import NonVacuity3

/-! Deliberately wrong variant of `spec_17_thm9`: the judge need not be computable.
The variant is false (`Negative3.n16_spec_17_thm9`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17_thm9 (J : QuestioningJudge Bool)
    (H : Set (MemoryRespondent Bool)) (hne : H.Nonempty)
    (hexcludes : ∀ σ, σ ∈ H → ¬ Computable σ)
    (htestable : MemoryQuestioningVerifiesInLimit J H ∨
      MemoryQuestioningVerifiesWithCertainty J Hᶜ) :
    Cardinal.continuum ≤ Cardinal.mk (MemoryAnswerSequences J.question H) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n16_spec_17_thm9 : ¬ type_of% @spec_17_thm9 := by
  intro h
  obtain ⟨χ, hχ⟩ := NonVacuity3.exists_not_computable
  obtain ⟨x, hx⟩ := Describability.Oracle.exists_oracle χ
  obtain ⟨M, -, hM⟩ := (Describability.Oracle.singleton_refutable_iff x χ).2 hx
  obtain ⟨σ₀, hσ₀⟩ := NonVacuity3.exists_respondent List.length χ
  have h := h (NonVacuity3.listener M) {σ | memoryAnswerSequence List.length σ = χ} ⟨σ₀, hσ₀⟩
    (fun σ hσ hc => hχ ((show memoryAnswerSequence List.length σ = χ from hσ) ▸
      NonVacuity3.computable_answers Computable.list_length hc))
    (.inr fun σ => by simp only [NonVacuity3.listener_sees]; exact hM _)
  refine absurd (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) (NonVacuity3.mk_singleton_lt χ))
    (not_lt.2 h)
  rintro _ ⟨σ, hσ, rfl⟩
  exact hσ

#print axioms Negative3.n16_spec_17_thm9
