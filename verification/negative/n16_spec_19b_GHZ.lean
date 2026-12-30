import NegativeLemmas

/-! Deliberately wrong variant of `spec_19b_GHZ`: "not unguessable" is replaced by "unguessable".
The variant is false (`Negative.n16_spec_19b_GHZ`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_19b_GHZ (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 3 Bool Bool (Bool × Bool),
      Computable M ∧ WinsEveryRound ghzGame z M) ↔ Unguessable z := by
  sorry

/-- The variant is false. -/
theorem Negative.n16_spec_19b_GHZ : ¬ type_of% @spec_19b_GHZ := by
  intro h
  refine Negative.not_unguessable_const ((h _).1 ⟨fun _ _ _ => false, Computable.const _, ?_⟩)
  exact fun _ => show ghzGame (fun _ _ => false) (false, false) = true by decide

#print axioms Negative.n16_spec_19b_GHZ
