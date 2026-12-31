import NonVacuity2b

/-! Deliberately wrong variant of `spec_7b`: the complement of H is said to be the Π⁰₁ class.
The variant is false (`Negative2b.n12_spec_7b`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_7b (H : Set Behaviour) :
    EffectivelyRefutableWithCertainty H → IsPi01Class Hᶜ := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n12_spec_7b : ¬ type_of% @spec_7b := by
  intro h
  refine NonVacuity2b.mem_of_prefixes (h _ Negative.refutable_zero) (fun _ => false) (fun n =>
    ⟨fun i => decide (n ≤ i), fun h0 => ?_, NonVacuity2b.prefix_late n⟩) fun _ => rfl
  simpa using h0 n

#print axioms Negative2b.n12_spec_7b
