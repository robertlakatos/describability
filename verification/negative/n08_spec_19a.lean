import NegativeLemmas

/-! Deliberately wrong variant of `spec_19a`: the condition that the input is unguessable is dropped.
The variant is false (`Negative.n08_spec_19a`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_19a {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (z : ℕ → Question) (M : LocalModel d Q A Question)
    (hwins : WinsEveryRound G z M) :
    ¬ Computable M := by
  sorry

/-- The variant is false. -/
theorem Negative.n08_spec_19a : ¬ type_of% @spec_19a := by
  intro h
  exact h (Or.inl rfl) chshGame (by decide) (fun _ => (false, false)) (fun _ _ _ => false)
    (fun _ => show chshGame (fun _ _ => false) (false, false) = true by decide) (Computable.const _)

#print axioms Negative.n08_spec_19a
