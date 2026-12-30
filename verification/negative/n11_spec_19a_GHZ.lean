import NegativeLemmas

/-! Deliberately wrong variant of `spec_19a_GHZ`: "not all three are computable" is replaced by "none is computable".
The variant is false (`Negative.n11_spec_19a_GHZ`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_19a_GHZ (z : ℕ → Bool × Bool) (D : GHZDevices)
    (hunguessable : Unguessable z) (hwins : GHZDevicesWinEveryRound D z) :
    ∀ i : Fin 3, ¬ Computable (D i) := by
  sorry

/-- The variant is false. -/
theorem Negative.n11_spec_19a_GHZ : ¬ type_of% @spec_19a_GHZ := by
  intro h
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  -- two devices always answer "no"; the third knows the whole input
  refine h z ![fun _ _ => false, fun _ _ => false,
    fun l _ => (z l.length).1 || (z l.length).2] hz (fun n => ?_) 0 (Computable.const _)
  simp [ghzDeviceHistory, boolXor]

#print axioms Negative.n11_spec_19a_GHZ
