import NegativeLemmas

/-! Deliberately wrong variant of `chsh_game_conditions`: "every table loses on some question" is replaced by "some table wins on every question".
The variant is false (`Negative.n09_chsh`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem chsh_game_conditions :
    (∃ t : AnswerTable 2 Bool Bool, ∀ q, chshGame t q = true) ∧
    (∀ q, ∃ t : AnswerTable 2 Bool Bool,
      ∀ q', q' ≠ q → chshGame t q' = true) := by
  sorry

/-- The variant is false. -/
theorem Negative.n09_chsh : ¬ type_of% @chsh_game_conditions := by
  decide

#print axioms Negative.n09_chsh
