import NonVacuity2

/-! Deliberately wrong variant of `spec_12_H2`: H2 is refutable with certainty.
The variant is false (`Negative2.n08_spec_12_H2`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_12_H2 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H2 E) ∧
    EffectivelyRefutableWithCertainty (H2 E) ∧
    EffectivelyRefutableInLimit (H2 E) ∧
    ¬ EffectivelyVerifiableInLimit (H2 E) := by
  sorry

/-- The variant is false. -/
theorem Negative2.n08_spec_12_H2 : ¬ type_of% @spec_12_H2 := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  have h := (h E).2.1
  rw [Bridge.spec_effectivelyRefutableWithCertainty_iff, Bridge2.spec_H2_eq] at h
  exact (Bridge2.pi1Of E).prop12_H2.2.1 h

#print axioms Negative2.n08_spec_12_H2
