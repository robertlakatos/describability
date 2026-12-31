import NonVacuity4

/-! Deliberately wrong variant of `spec_19c_nonlocal`: the model sees the earlier questions only.
The variant is false (`Negative4.n05_spec_19c_nonlocal`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19c_nonlocal {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (h : EveryQuestionHasWinningTable G) :
    ∃ N : LocalModel d Q A Question, Computable N ∧
      ∀ z : ℕ → Question, WinsEveryRound G z N := by
  sorry

/-- The variant is false. -/
theorem Negative4.n05_spec_19c_nonlocal : ¬ type_of% @spec_19c_nonlocal := by
  intro h
  obtain ⟨N, -, hN⟩ := h chshGame winningTable_examples.1
  obtain ⟨q, hq⟩ := chsh_conditions.1 (N [])
  exact Bool.noConfusion (hq.symm.trans (hN (fun _ => q) 0))

#print axioms Negative4.n05_spec_19c_nonlocal
