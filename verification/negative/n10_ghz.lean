import NegativeLemmas

/-! Deliberately wrong variant of `ghz_game_conditions`: the table has to win on the sacrificed question too.
The variant is false (`Negative.n10_ghz`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem ghz_game_conditions :
    (∀ t : AnswerTable 3 Bool Bool, ∃ q, ghzGame t q = false) ∧
    (∀ _ : Bool × Bool, ∃ t : AnswerTable 3 Bool Bool,
      ∀ q', ghzGame t q' = true) := by
  sorry

/-- The variant is false. -/
theorem Negative.n10_ghz : ¬ type_of% @ghz_game_conditions := by
  decide

#print axioms Negative.n10_ghz
