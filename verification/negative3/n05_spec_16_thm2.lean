import NonVacuity3

/-! Deliberately wrong variant of `spec_16_thm2`: it says that K itself, not its complement, cannot be verified in the limit.
The variant is false (`Negative3.n05_spec_16_thm2`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_thm2 :
    ¬ ∃ J : QuestioningJudge Bool,
      QuestioningVerifiesInLimit J {ω : Behaviour | ω ∈ K} := by
  sorry

/-- The variant is false. -/
theorem Negative3.n05_spec_16_thm2 : ¬ type_of% @spec_16_thm2 := by
  intro h
  exact h NonVacuity3.K_limit.1

#print axioms Negative3.n05_spec_16_thm2
