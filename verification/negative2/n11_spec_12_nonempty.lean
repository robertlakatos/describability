import NonVacuity2

/-! Deliberately wrong variant of `spec_12_nonempty`: H4 is empty.
The variant is false (`Negative2.n11_spec_12_nonempty`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_12_nonempty (E : ArithmeticEnumeration) : H4 E = ∅ := by
  sorry

/-- The variant is false. -/
theorem Negative2.n11_spec_12_nonempty : ¬ type_of% @spec_12_nonempty := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  exact (Bridge2.H4_nonempty E).ne_empty (h E)

#print axioms Negative2.n11_spec_12_nonempty
