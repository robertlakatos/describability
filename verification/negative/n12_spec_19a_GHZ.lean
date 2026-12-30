import NegativeLemmas

/-! Deliberately wrong variant of `spec_19a_GHZ`: the condition that the input is unguessable is dropped.
The variant is false (`Negative.n12_spec_19a_GHZ`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_19a_GHZ (z : ℕ → Bool × Bool) (D : GHZDevices)
    (hwins : GHZDevicesWinEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  sorry

/-- The variant is false. -/
theorem Negative.n12_spec_19a_GHZ : ¬ type_of% @spec_19a_GHZ := by
  intro h
  exact h (fun _ => (false, false)) (fun _ _ _ => false) (fun _ => rfl) fun _ => Computable.const _

#print axioms Negative.n12_spec_19a_GHZ
