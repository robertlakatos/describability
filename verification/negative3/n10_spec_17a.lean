import NonVacuity3

/-! Deliberately wrong variant of `spec_17a`: the other respondent is computable.
The variant is false (`Negative3.n10_spec_17a`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17a (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent Bool) :
    ∃ σ' : MemoryRespondent Bool, Computable σ' ∧
      ∀ n, memoryTranscript q σ' n = memoryTranscript q σ n := by
  sorry

/-- The variant is false. -/
theorem Negative3.n10_spec_17a : ¬ type_of% @spec_17a := by
  intro h
  obtain ⟨χ, hχ⟩ := NonVacuity3.exists_not_computable
  obtain ⟨σ, hσ⟩ := NonVacuity3.exists_respondent (fun _ => 0) χ
  obtain ⟨σ', hc, he⟩ := h (fun _ => 0) σ
  have h1 := NonVacuity3.computable_answers (Computable.const 0) hc
  have h2 : memoryAnswerSequence (fun _ => 0) σ' = memoryAnswerSequence (fun _ => 0) σ := by
    funext n
    have := he (n + 1)
    simp only [memoryTranscript, he n] at this
    simpa [memoryAnswerSequence, he n] using this
  exact hχ (hσ ▸ h2 ▸ h1)

#print axioms Negative3.n10_spec_17a
