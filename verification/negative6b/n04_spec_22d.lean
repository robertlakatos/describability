import NonVacuity6b

/-! Deliberately wrong variant of `spec_22d`: the complement of K. The variant is
false (`Negative6b.n04_spec_22d`), and Comparator must reject it. -/

open Part6
open Describability

/-- Wrong on purpose. -/
theorem Part6.spec_22d (x : NatBehaviour) :
    RelVerifiesInLimit x Kᶜ ↔ Part6.HighOracle x := by
  sorry

/-- The variant is false: no oracle is enough for the complement of K. -/
theorem Negative6b.n04_spec_22d : ¬ type_of% @Part6.spec_22d := by
  intro h
  exact Oracle.thm2_every_oracle _ ((Bridge3.relLimit_iff _ _).1 ((h (OracleJump EmptyOracle)).2 Machine6.high_halting))

#print axioms Negative6b.n04_spec_22d
