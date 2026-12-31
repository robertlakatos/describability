import NonVacuity2

/-! Deliberately wrong variant of `spec_12_H4`: H4 is not refutable with certainty.
The variant is false (`Negative2.n10_spec_12_H4`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_12_H4 (E : ArithmeticEnumeration) :
    ExcludesEveryMachine (H4 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H4 E) ∧
    EffectivelyRefutableInLimit (H4 E) ∧
    EffectivelyVerifiableInLimit (H4 E) := by
  sorry

/-- The variant is false. -/
theorem Negative2.n10_spec_12_H4 : ¬ type_of% @spec_12_H4 := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  exact (h E).2.1 (Bridge2.H4_refutable E)

#print axioms Negative2.n10_spec_12_H4
