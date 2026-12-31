import NonVacuity3

/-! Deliberately wrong variant of `spec_17b`: the condition that the verdict settles on yes for no computable respondent is missing.
The variant is false (`Negative3.n13_spec_17b`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17b (q : List (ℕ × Bool) → ℕ) :
    ¬ ∃ M : List (ℕ × Bool) → Bool,
      (∀ σ : MemoryRespondent Bool,
        ¬ Computable (memoryAnswerSequence q σ) → MemorySettlesYes M q σ) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n13_spec_17b : ¬ type_of% @spec_17b := by
  intro h
  exact h (fun _ => 0) ⟨fun _ => true, fun _ _ => ⟨0, fun _ _ => rfl⟩⟩

#print axioms Negative3.n13_spec_17b
