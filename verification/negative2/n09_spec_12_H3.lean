import NonVacuity2

/-! Deliberately wrong variant of `spec_12_H3`: H3 is verifiable in the limit.
The variant is false (`Negative2.n09_spec_12_H3`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_12_H3 (E : ArithmeticEnumeration) :
    H3 E = {TruePiOneCharacteristic E} ∧
    ExcludesEveryMachine (H3 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H3 E) ∧
    EffectivelyRefutableInLimit (H3 E) ∧
    EffectivelyVerifiableInLimit (H3 E) := by
  sorry

/-- The variant is false. -/
theorem Negative2.n09_spec_12_H3 : ¬ type_of% @spec_12_H3 := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  have h := (h E).2.2.2.2
  rw [Bridge.spec_effectivelyVerifiableInLimit_iff, Bridge2.spec_H3_eq] at h
  exact (Bridge2.pi1Of E).prop12_H3.2.2.2 h

#print axioms Negative2.n09_spec_12_H3
