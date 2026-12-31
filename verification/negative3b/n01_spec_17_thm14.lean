import NonVacuity3b

/-! Deliberately wrong variant of `spec_17_thm14`: refutable memory formats only for computable f.
The variant is false (`Negative3b.n01_spec_17_thm14`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_17_thm14 (f : ℕ → ℕ) :
    (HasMemoryRefutableWitnessFormat f ↔ Computable f) ∧
    (HasMemoryLimitWitnessFormat f ↔ Hyperarithmetical f) := by
  sorry

/-- The variant is false. -/
theorem Negative3b.n01_spec_17_thm14 : ¬ type_of% @spec_17_thm14 := by
  intro h
  obtain ⟨⟨f, hc, hf, -⟩, -⟩ := NonVacuity3b.memoryFormats_examples
  exact hc ((h f).1.1 hf)

#print axioms Negative3b.n01_spec_17_thm14
