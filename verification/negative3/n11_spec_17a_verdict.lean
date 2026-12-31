import NonVacuity3

/-! Deliberately wrong variant of `spec_17a_verdict`: even “the answers received are not computable” cannot be read off from the whole transcript.
The variant is false (`Negative3.n11_spec_17a_verdict`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17a_verdict (q : List (ℕ × Bool) → ℕ) :
    (¬ ∃ M : List (ℕ × Bool) → Bool,
      ∀ σ : MemoryRespondent Bool,
        MemorySettlesYes M q σ ↔ ¬ Computable σ) ∧
    (¬ ∃ V : (ℕ → List (ℕ × Bool)) → Bool,
      ∀ σ : MemoryRespondent Bool,
        V (FullMemoryTranscript q σ) = true ↔ ¬ Computable (memoryAnswerSequence q σ)) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n11_spec_17a_verdict : ¬ type_of% @spec_17a_verdict := by
  classical
  intro h
  refine (h fun _ => 0).2 ⟨fun t => decide (¬ Computable fun n => ((t (n + 1)).getLastD (0, false)).2),
    fun σ => ?_⟩
  have : (fun n => ((FullMemoryTranscript (fun _ => 0) σ (n + 1)).getLastD (0, false)).2) =
      memoryAnswerSequence (fun _ => 0) σ := by
    funext n
    simp [FullMemoryTranscript, memoryTranscript, memoryAnswerSequence]
  beta_reduce
  rw [this, decide_eq_true_eq]

#print axioms Negative3.n11_spec_17a_verdict
