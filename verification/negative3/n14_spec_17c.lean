import NonVacuity3

/-! Deliberately wrong variant of `spec_17c`: it speaks of the computable respondents, not of the others.
The variant is false (`Negative3.n14_spec_17c`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17c :
    ¬ ∃ J : RestartingJudge,
      RestartVerifiesInLimit J {σ : MemoryRespondent Bool | Computable σ} := by
  sorry

/-- The variant is false. -/
theorem Negative3.n14_spec_17c : ¬ type_of% @spec_17c := by
  intro h
  obtain ⟨M, hM⟩ := NonVacuity3.limit_examples.2.2.1
  -- the judge goes through all lists of questions
  let J : RestartingJudge := ⟨fun t => Denumerable.ofNat (List ℕ) t.length, fun t => M (t.map Prod.snd)⟩
  have hJ : ∀ σ n, (restartTranscript J σ n).length = n ∧ (restartTranscript J σ n).map Prod.snd =
      (List.range n).map fun c => σ (Denumerable.ofNat (List ℕ) c) := by
    intro σ n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => simp [restartTranscript, ih.1, ih.2, List.range_succ, J]
  refine h ⟨J, fun σ => ?_⟩
  have h1 := hM fun c => σ (Denumerable.ofNat (List ℕ) c)
  have h2 : Computable σ ↔ Computable fun c => σ (Denumerable.ofNat (List ℕ) c) :=
    ⟨fun hc => hc.comp (Computable.ofNat (List ℕ)), fun hc =>
      (hc.comp Computable.encode).of_eq fun l => by simp⟩
  simp only [J] at hJ ⊢
  simp only [(hJ σ _).2]
  exact h2.trans h1

#print axioms Negative3.n14_spec_17c
