import NonVacuity2c

/-! Deliberately wrong variant of `spec_14_sigma`: any hypothesis H is allowed, not only a Σ¹₁ one without parameters.
The variant is false (`Negative2c.n08_spec_14_sigma`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_14_sigma (f : ℕ → ℕ) :
    (∃ (Φ : TuringFunctional) (H : Set NatBehaviour), IsWitnessFormat f Φ H) ↔
      Hyperarithmetical f := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n08_spec_14_sigma : ¬ type_of% @spec_14_sigma := by
  intro h
  obtain ⟨f, hf⟩ := NonVacuity2c.hyp_spec_14b
  exact hf ((h f).1 ⟨_, _, NonVacuity2c.singleton_format f⟩)

#print axioms Negative2c.n08_spec_14_sigma
