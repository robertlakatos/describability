import NonVacuity3

/-! Deliberately wrong variant of `spec_18d`: the oracle does not enlarge the class: f is hyperarithmetical, not only in x.
The variant is false (`Negative3.n22_spec_18d`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18d (x : NatBehaviour) (f : ℕ → ℕ) :
    (HasRelRefutableWitnessFormat x f ↔ Hyperarithmetical f) ∧
    (HasRelLimitWitnessFormat x f ↔ Hyperarithmetical f) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n22_spec_18d : ¬ type_of% @spec_18d := by
  intro h
  obtain ⟨f, hf⟩ := Negative.exists_not_hyp
  exact hf ((h f f).1.1 ((Bridge3.relRefutableFormat_iff f f).2 ((Bridge3.rel_format_refutable_iff f f).2
    ((Bridge3.hyperarithmeticalIn_iff f f).1 (NonVacuity3.hypIn_self f)))))

#print axioms Negative3.n22_spec_18d
