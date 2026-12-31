import NonVacuity3b

/-! Deliberately wrong variant of `spec_17_thm14`: limit-verifiable memory formats for every f.
The variant is false (`Negative3b.n02_spec_17_thm14`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17_thm14 (f : ℕ → ℕ) :
    (HasMemoryRefutableWitnessFormat f ↔ Hyperarithmetical f) ∧
    HasMemoryLimitWitnessFormat f := by
  sorry

/-- The variant is false. -/
theorem Negative3b.n02_spec_17_thm14 : ¬ type_of% @spec_17_thm14 := by
  intro h
  obtain ⟨-, f, -, hf⟩ := NonVacuity3b.memoryFormats_examples
  exact hf (h f).2

#print axioms Negative3b.n02_spec_17_thm14
