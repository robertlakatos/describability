import NonVacuity2c

/-! Deliberately wrong variant of `spec_13_refutable`: the complement is refutable, that is, H5 is verifiable with certainty.
The variant is false (`Negative2c.n03_spec_13_refutable`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_13_refutable (E : ArithmeticEnumeration) :
    EffectivelyRefutableNatWithCertainty (H5 E)ᶜ := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n03_spec_13_refutable : ¬ type_of% @spec_13_refutable := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  obtain ⟨M, -, hM⟩ := h E
  exact NonVacuity2c.compl_H5_not_refutable E ⟨M, hM⟩

#print axioms Negative2c.n03_spec_13_refutable
