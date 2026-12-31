import NonVacuity2

/-! Deliberately wrong variant of `spec_11`: the set itself is enumerable, not its complement.
The variant is false (`Negative2.n05_spec_11`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_11 (E : ArithmeticEnumeration) :
    ¬ DecidableSet (TruePiOneIndices E) ∧
      EnumerableSet (TruePiOneIndices E) := by
  sorry

/-- The variant is false. -/
theorem Negative2.n05_spec_11 : ¬ type_of% @spec_11 := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  have hn := (Bridge2.pi1Of E).lemma11a
  rw [← Bridge2.spec_truePiOneIndices_eq] at hn
  exact hn (ComputablePred.computable_iff_re_compl_re'.2
    ⟨(Bridge2.spec_enumerableSet_iff _).1 (h E).2, NonVacuity2.compl_re E⟩)

#print axioms Negative2.n05_spec_11
