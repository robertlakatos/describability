import NonVacuity2c

/-! Deliberately wrong variant of `spec_14b`: the hypothesis is only that f is not computable.
The variant is false (`Negative2c.n06_spec_14b`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_14b (f : ℕ → ℕ) (hf : ¬ Computable f) :
    (¬ ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
        IsWitnessFormat f Φ H ∧ Sigma11NatClass H) ∧
    ¬ HasEffectiveNatRefutableWitnessFormat f ∧
    ¬ HasEffectiveNatLimitWitnessFormat f := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n06_spec_14b : ¬ type_of% @spec_14b := by
  intro h
  obtain ⟨f, hf, hc⟩ := NonVacuity2c.hyp_spec_14a
  exact (h f hc).2.1 ((Bridge2c.spec_refutableFormat_iff f).2 hf)

#print axioms Negative2c.n06_spec_14b
