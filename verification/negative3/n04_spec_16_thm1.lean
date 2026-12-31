import NonVacuity3

/-! Deliberately wrong variant of `spec_16_thm1`: the hypothesis "H is non-empty" is missing.
The variant is false (`Negative3.n04_spec_16_thm1`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_thm1 :
    (∀ H : Set Behaviour, (∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J H) →
      ∃ ω, Computable ω ∧ ω ∈ H) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J K) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J Kᶜ) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n04_spec_16_thm1 : ¬ type_of% @spec_16_thm1 := by
  intro h
  obtain ⟨_, _, h⟩ := h.1 ∅ ⟨⟨fun _ => 0, fun _ => false⟩, fun _ =>
    ⟨False.elim, fun ⟨_, h⟩ => Bool.noConfusion h⟩⟩
  exact h

#print axioms Negative3.n04_spec_16_thm1
