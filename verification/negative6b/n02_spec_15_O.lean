import NonVacuity6b

/-! Deliberately wrong variant of `spec_15_O`: the last format exists. The variant is
false (`Negative6b.n02_spec_15_O`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.spec_15_O :
    Pi11Complete KleeneO ∧ ¬ Sigma11Definable KleeneO ∧ ¬ Delta11Definable KleeneO ∧
      ¬ Hyperarithmetical KleeneOCharacteristic ∧
      ¬ HasEffectivelyRefutableWitnessFormat KleeneOCharacteristic ∧
      HasEffectivelyLimitWitnessFormat KleeneOCharacteristic := by
  sorry

/-- The variant is false: the characteristic function of O is not hyperarithmetical. -/
theorem Negative6b.n02_spec_15_O : ¬ type_of% @Part6.spec_15_O := by
  intro h
  exact h.2.2.2.1 ((Bridge2c.spec_limitFormat_iff _).1 h.2.2.2.2.2)

#print axioms Negative6b.n02_spec_15_O
