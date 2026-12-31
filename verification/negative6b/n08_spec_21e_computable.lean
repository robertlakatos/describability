import NonVacuity6a

/-! Deliberately wrong variant of `spec_21e_computable`: the questioning judge need not be computable. The variant is
false (`Negative6a.n03_spec_21e_computable`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem Part6.spec_21e_computable (J : RandomizedQuestioningJudge) :
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  sorry

/-- The variant is false: a judge that compares the answers with a χ that is not computable. -/
theorem Negative6a.n03_spec_21e_computable : ¬ type_of% @Part6.spec_21e_computable := by
  intro h
  obtain ⟨χ, hχ, -⟩ := Negative.exists_not_computable_ext []
  exact Bridge6a.compareJudge_no_passive hχ (h _)

#print axioms Negative6a.n03_spec_21e_computable
