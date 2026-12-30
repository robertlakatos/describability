import NegativeLemmas

/-! Deliberately wrong variant of `spec_19b`: the condition that one question can be sacrificed is dropped.
The variant is false (`Negative.n13_spec_19b`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_19b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧ WinsEveryRound G z M) ↔
      ¬ Unguessable z := by
  sorry

/-- The variant is false. -/
theorem Negative.n13_spec_19b : ¬ type_of% @spec_19b := by
  intro h
  -- the table does not matter: question `false` is always lost
  obtain ⟨M, -, hM⟩ := (h (d := 2) (Q := Unit) (A := Unit) (Question := Bool) (Or.inl rfl)
    (fun _ q => q) (fun _ => ⟨false, rfl⟩) fun _ => false).2 fun hz => by
      obtain ⟨n, hn⟩ := hz (fun _ => true) (Computable.const _)
      exact Bool.false_ne_true hn.symm
  exact Bool.false_ne_true (hM 0)

#print axioms Negative.n13_spec_19b
