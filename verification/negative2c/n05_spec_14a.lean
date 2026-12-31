import NonVacuity2c

/-! Deliberately wrong variant of `spec_14a`: the hypothesis "f is hyperarithmetical" is missing.
The variant is false (`Negative2c.n05_spec_14a`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_14a (f : ℕ → ℕ) :
    HasEffectiveNatRefutableWitnessFormat f := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n05_spec_14a : ¬ type_of% @spec_14a := by
  intro h
  obtain ⟨f, hf⟩ := NonVacuity2c.hyp_spec_14b
  exact hf ((Bridge2c.spec_refutableFormat_iff f).1 (h f))

#print axioms Negative2c.n05_spec_14a
