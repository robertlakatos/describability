import NonVacuity2c

/-! Deliberately wrong variant of `spec_13_excludes`: the complement of H5 instead of H5.
The variant is false (`Negative2c.n02_spec_13_excludes`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_13_excludes (E : ArithmeticEnumeration) :
    ∀ y, y ∈ (H5 E)ᶜ → ¬ Computable y := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n02_spec_13_excludes : ¬ type_of% @spec_13_excludes := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  exact h E _ (NonVacuity2c.H5_examples E).2.2 (Computable.const 0)

#print axioms Negative2c.n02_spec_13_excludes
