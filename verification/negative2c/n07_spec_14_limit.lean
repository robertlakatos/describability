import NonVacuity2c

/-! Deliberately wrong variant of `spec_14_limit`: limit-verifiable formats only for computable f.
The variant is false (`Negative2c.n07_spec_14_limit`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_14_limit (f : ℕ → ℕ) :
    HasEffectiveNatLimitWitnessFormat f ↔ Computable f := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n07_spec_14_limit : ¬ type_of% @spec_14_limit := by
  intro h
  obtain ⟨f, hf, hc⟩ := NonVacuity2c.hyp_spec_14a
  exact hc ((h f).1 ((Bridge2c.spec_limitFormat_iff f).2 hf))

#print axioms Negative2c.n07_spec_14_limit
