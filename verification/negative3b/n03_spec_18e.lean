import NonVacuity3b

/-! Deliberately wrong variant of `spec_18e`: the complement of H5 is refutable relative to every oracle.
The variant is false (`Negative3b.n03_spec_18e`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18e (E : ArithmeticEnumeration) :
    ¬ Computable (CanonicalTarskiBehaviour E) ∧
    ∀ x : NatBehaviour, RelNatRefutableWithCertainty x (H5 E)ᶜ := by
  sorry

/-- The variant is false. -/
theorem Negative3b.n03_spec_18e : ¬ type_of% @spec_18e := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  obtain ⟨M, -, hM⟩ := (h E).2 fun _ => 0
  exact NonVacuity2c.compl_H5_not_refutable E ⟨M, hM⟩

#print axioms Negative3b.n03_spec_18e
