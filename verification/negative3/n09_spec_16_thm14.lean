import NonVacuity3

/-! Deliberately wrong variant of `spec_16_thm14`: only computable functions have a refutable format.
The variant is false (`Negative3.n09_spec_16_thm14`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_thm14 (f : ℕ → ℕ) :
    (HasQuestioningRefutableWitnessFormat f ↔ Computable f) ∧
    (HasQuestioningLimitWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningSigma11WitnessFormat f ↔ Hyperarithmetical f) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n09_spec_16_thm14 : ¬ type_of% @spec_16_thm14 := by
  intro h
  -- a behaviour that a computable judge singles out and that is not computable
  obtain ⟨y, hy, hn⟩ := Describability.Oracle.baire_gap_nat
  have h0 : Computable fun _ : ℕ => (0 : ℕ) := Computable.const 0
  refine hn _ h0 (Describability.Oracle.RecFn.of_computable _ ((h y).1.1 ?_))
  rw [(Bridge3.questioningFormats_iff y).1, Bridge.spec_hyperarithmetical_iff,
    ← Describability.Oracle.hyperarithmeticIn_computable h0]
  exact Describability.Oracle.baire_singleton (hy _)

#print axioms Negative3.n09_spec_16_thm14
