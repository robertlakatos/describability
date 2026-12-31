import NonVacuity2

/-! Deliberately wrong variant of `nonempty_ArithmeticEnumeration`: there is no enumeration.
The variant is false (`Negative2.n04_nonempty`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem nonempty_ArithmeticEnumeration : IsEmpty ArithmeticEnumeration := by
  sorry

/-- The variant is false. -/
theorem Negative2.n04_nonempty : ¬ type_of% @nonempty_ArithmeticEnumeration := by
  exact fun h => Bridge2.nonempty_enumeration.elim h.false

#print axioms Negative2.n04_nonempty
