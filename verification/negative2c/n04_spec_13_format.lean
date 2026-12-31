import NonVacuity2c

/-! Deliberately wrong variant of `spec_13_format`: every functional reads off χ_TA, instead of some functional.
The variant is false (`Negative2c.n04_spec_13_format`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_13_format (E : ArithmeticEnumeration) :
    ∀ Φ : TuringFunctional,
      IsWitnessFormat (TrueArithmeticCharacteristic E) Φ (H5 E) ∧
      EffectivelyRefutableNatWithCertainty (H5 E) := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n04_spec_13_format : ¬ type_of% @spec_13_format := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  obtain ⟨-, h⟩ := (h E ⟨fun _ => none, Computable.const _, fun _ _ _ _ _ h => h⟩).1
  obtain ⟨_, h⟩ := h _ (Bridge2c.canonical_mem E) 0
  exact Option.noConfusion rfl (heq_of_eq h)

#print axioms Negative2c.n04_spec_13_format
