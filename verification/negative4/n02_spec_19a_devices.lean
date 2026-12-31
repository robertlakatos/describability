import NonVacuity4

/-! Deliberately wrong variant of `spec_19a_devices`: "not all three are computable" is replaced by "none is computable".
The variant is false (`Negative4.n02_spec_19a_devices`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19a_devices (z : ℕ → Bool × Bool) (D : GHZSeparatedDevices)
    (hunguessable : Unguessable z) (hwins : GHZSeparatedWinsEveryRound D z) :
    ∀ i : Fin 3, ¬ Computable (D i) := by
  sorry

/-- The variant is false. -/
theorem Negative4.n02_spec_19a_devices : ¬ type_of% @spec_19a_devices := by
  intro h
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  exact h z _ hz (separated_wins z) 0 (Computable.const _)

#print axioms Negative4.n02_spec_19a_devices
