import NonVacuity4

/-! Deliberately wrong variant of `spec_19c`: the local model that wins is required to be computable.
The variant is false (`Negative4.n03_spec_19c`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19c {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) :
    EveryQuestionHasWinningTable G ↔
      ∀ z : ℕ → Question, ∃ M : LocalModel d Q A Question,
        Computable M ∧ WinsEveryRound G z M := by
  sorry

/-- The variant is false. -/
theorem Negative4.n03_spec_19c : ¬ type_of% @spec_19c := by
  intro h
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  obtain ⟨M, hM, hw⟩ := (h chshGame).1 winningTable_examples.1 z
  exact Describability.Bell.certifies_nonmachine (G := Bridge.toGame chshGame) chsh_conditions.1
    ((Bridge.spec_unguessable_iff z).1 hz) ((Bridge.spec_winsEveryRound_iff _ _ _).1 hw) hM

#print axioms Negative4.n03_spec_19c
