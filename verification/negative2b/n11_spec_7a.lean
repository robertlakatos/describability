import NonVacuity2b

/-! Deliberately wrong variant of `spec_7a`: one Π⁰₁ class instead of a union of them.
The variant is false (`Negative2b.n11_spec_7a`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_7a (H : Set Behaviour) :
    EffectivelyVerifiableInLimit H → IsPi01Class H := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n11_spec_7a : ¬ type_of% @spec_7a := by
  intro h
  exact NonVacuity2b.someYes_not_pi01 (h _ NonVacuity2b.someYes_limit)

#print axioms Negative2b.n11_spec_7a
