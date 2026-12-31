import NonVacuity3

/-! Deliberately wrong variant of `spec_17_thm1a`: the hypothesis "H is non-empty" is missing.
The variant is false (`Negative3.n15_spec_17_thm1a`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17_thm1a (H : Set (MemoryRespondent Bool))
    (hverify : ∃ J : QuestioningJudge Bool, MemoryQuestioningVerifiesWithCertainty J H) :
    ∃ σ, σ ∈ H ∧ Computable σ := by
  sorry

/-- The variant is false. -/
theorem Negative3.n15_spec_17_thm1a : ¬ type_of% @spec_17_thm1a := by
  intro h
  obtain ⟨_, h, _⟩ := h ∅ ⟨⟨fun _ => 0, fun _ => false⟩, fun _ =>
    ⟨False.elim, fun ⟨_, h⟩ => Bool.noConfusion h⟩⟩
  exact h

#print axioms Negative3.n15_spec_17_thm1a
