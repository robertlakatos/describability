import NonVacuity4

/-! Deliberately wrong variant of `spec_20b`: the condition that one question can be sacrificed is dropped.
The variant is false (`Negative4.n11_spec_20b`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (huniform : ∀ q, ν q = 1 / Fintype.card Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧
      ClassicalValue G ν < UpperWinningRate G z M) ↔ ¬ NuStochastic z ν := by
  sorry

/-- The variant is false. -/
theorem Negative4.n11_spec_20b : ¬ type_of% @spec_20b := by
  intro h
  -- the game that is always lost, on a constant input
  obtain ⟨M, -, hM⟩ := (h (d := 2) (Q := Bool) (A := Bool) (fun _ _ => false) unif unif_distribution
    (fun _ => rfl) (fun _ => ⟨(true, true), rfl⟩) fun _ => (true, true)).2
    (not_nuStochastic unif_distribution unif_lt_one (Computable.const _))
  rw [UpperWinningRate, show ModelWinningBehaviour _ _ M = fun _ => false from rfl,
    rate_examples.2.2.1] at hM
  refine absurd hM (not_lt.2 (le_csSup ⟨0, ?_⟩ ⟨fun _ _ => false, by simp⟩))
  rintro _ ⟨_, rfl⟩
  simp

#print axioms Negative4.n11_spec_20b
