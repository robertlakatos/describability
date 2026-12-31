import NonVacuity2

/-! Deliberately wrong variant of `spec_11`: the set is decidable.
The variant is false (`Negative2.n06_spec_11`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_11 (E : ArithmeticEnumeration) :
    DecidableSet (TruePiOneIndices E) ∧
      EnumerableSet (TruePiOneIndices E)ᶜ := by
  sorry

/-- The variant is false. -/
theorem Negative2.n06_spec_11 : ¬ type_of% @spec_11 := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  have hn := (Bridge2.pi1Of E).lemma11a
  rw [← Bridge2.spec_truePiOneIndices_eq] at hn
  exact hn ((Bridge2.spec_decidableSet_iff _).1 (h E).1)

#print axioms Negative2.n06_spec_11
