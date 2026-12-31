import NonVacuity4

/-! Deliberately wrong variant of `spec_19c_necessary`: the conclusion is that one table wins on every question.
The variant is false (`Negative4.n04_spec_19c_necessary`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19c_necessary {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question)
    (h : ∀ z : ℕ → Question, ∃ M : LocalModel d Q A Question,
      WinsEveryRound G z M) :
    ∃ t, ∀ q, G t q = true := by
  sorry

/-- The variant is false. -/
theorem Negative4.n04_spec_19c_necessary : ¬ type_of% @spec_19c_necessary := by
  intro h
  obtain ⟨t, ht⟩ := h chshGame fun z => by
    choose t ht using winningTable_examples.1
    exact ⟨fun l => t (z l.length), fun n => by simp [questionHistory, ht]⟩
  obtain ⟨q, hq⟩ := chsh_conditions.1 t
  exact Bool.noConfusion (hq.symm.trans (ht q))

#print axioms Negative4.n04_spec_19c_necessary
