import NonVacuity3

/-! Deliberately wrong variant of `spec_17a_single`: even “the respondent has the transcript of σ₀” cannot be read off from the whole transcript.
The variant is false (`Negative3.n12_spec_17a_single`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17a_single (q : List (ℕ × Bool) → ℕ)
    (σ₀ : MemoryRespondent Bool) :
    (¬ ∃ M : List (ℕ × Bool) → Bool,
      ∀ σ : MemoryRespondent Bool, MemorySettlesYes M q σ ↔ σ = σ₀) ∧
    (¬ ∃ V : (ℕ → List (ℕ × Bool)) → Bool,
      ∀ σ : MemoryRespondent Bool,
        V (FullMemoryTranscript q σ) = true ↔
          FullMemoryTranscript q σ = FullMemoryTranscript q σ₀) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n12_spec_17a_single : ¬ type_of% @spec_17a_single := by
  classical
  intro h
  exact (h (fun _ => 0) fun _ => true).2 ⟨fun t => decide (t = _), fun σ => decide_eq_true_iff⟩

#print axioms Negative3.n12_spec_17a_single
