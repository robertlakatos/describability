import NonVacuity4

/-! Deliberately wrong variant of `spec_19a_devices`: the condition that the input is unguessable is dropped.
The variant is false (`Negative4.n01_spec_19a_devices`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19a_devices (z : ℕ → Bool × Bool) (D : GHZSeparatedDevices)
    (hwins : GHZSeparatedWinsEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  sorry

/-- The variant is false. -/
theorem Negative4.n01_spec_19a_devices : ¬ type_of% @spec_19a_devices := by
  intro h
  exact h (fun _ => (false, false)) (fun _ _ _ => false) separatedDevices_examples.2.1
    fun _ => Computable.const _

#print axioms Negative4.n01_spec_19a_devices
