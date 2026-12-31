import NonVacuity2

/-! Deliberately wrong variant of `spec_1b`: K can be refuted with certainty.
The variant is false (`Negative2.n03_spec_1b`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_1b :
    (¬ ∃ M : Method, VerifiesWithCertainty M K) ∧
    (∃ M : Method, VerifiesWithCertainty M Kᶜ) := by
  sorry

/-- The variant is false. -/
theorem Negative2.n03_spec_1b : ¬ type_of% @spec_1b := by
  intro h
  rw [Bridge.spec_verifiableWithCertainty_iff, Bridge.spec_verifiableWithCertainty_iff] at h
  exact Describability.CantorSpace.thm1b.2 h.2

#print axioms Negative2.n03_spec_1b
