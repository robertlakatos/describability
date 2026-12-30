import NegativeLemmas

/-! Deliberately wrong variant of `spec_19b`: the condition that every table loses on some question is dropped.
The variant is false (`Negative.n14_spec_19b`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_19b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (honeQuestionCanBeSacrificed :
      ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧ WinsEveryRound G z M) ↔
      ¬ Unguessable z := by
  sorry

/-- The variant is false. -/
theorem Negative.n14_spec_19b : ¬ type_of% @spec_19b := by
  intro h
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  exact (h (d := 2) (Q := Unit) (A := Unit) (Or.inl rfl) (fun _ _ => true)
    (fun _ => ⟨fun _ _ => (), fun _ _ => rfl⟩) z).1
    ⟨fun _ _ _ => (), Computable.const _, fun _ => rfl⟩ hz

#print axioms Negative.n14_spec_19b
