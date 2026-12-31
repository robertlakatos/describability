import NonVacuity2

/-! Deliberately wrong variant of `spec_12_H1`: H1 excludes every machine.
The variant is false (`Negative2.n07_spec_12_H1`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_12_H1 (E : ArithmeticEnumeration) :
    ExcludesEveryMachine (H1 E) ∧
    EffectivelyRefutableWithCertainty (H1 E) ∧
    EffectivelyRefutableInLimit (H1 E) ∧
    EffectivelyVerifiableInLimit (H1 E) := by
  sorry

/-- The variant is false. -/
theorem Negative2.n07_spec_12_H1 : ¬ type_of% @spec_12_H1 := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  exact (h E).1 (fun _ => false) (fun _ h => Bool.noConfusion h) (Computable.const _)

#print axioms Negative2.n07_spec_12_H1
