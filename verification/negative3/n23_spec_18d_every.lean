import NonVacuity3

/-! Deliberately wrong variant of `spec_18d_every`: one oracle serves all functions.
The variant is false (`Negative3.n23_spec_18d_every`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18d_every :
    ∃ x : NatBehaviour, ∀ f : ℕ → ℕ,
      HasRelRefutableWitnessFormat x f ∧ HasRelLimitWitnessFormat x f := by
  sorry

/-- The variant is false. -/
theorem Negative3.n23_spec_18d_every : ¬ type_of% @spec_18d_every := by
  rintro ⟨x, h⟩
  obtain ⟨f, hf⟩ := (NonVacuity3.relative_formats_examples x).2.2.1.2
  exact hf (h f).1

#print axioms Negative3.n23_spec_18d_every
