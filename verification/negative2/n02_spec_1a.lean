import NonVacuity2

/-! Deliberately wrong variant of `spec_1a`: verification with certainty is replaced by verification in the limit.
The variant is false (`Negative2.n02_spec_1a`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_1a (H : Set Behaviour) (hne : H.Nonempty)
    (hverify : ∃ M : Method, VerifiesInLimit M H) :
    ∃ ω, Computable ω ∧ ω ∈ H := by
  sorry

/-- The variant is false. -/
theorem Negative2.n02_spec_1a : ¬ type_of% @spec_1a := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  have hl := Describability.SentEnum.limit_of_surelyRefutable'
    ((Bridge.spec_effectivelyRefutableWithCertainty_iff _).1 (Bridge2.H4_refutable E))
  obtain ⟨M, -, hM⟩ := (Bridge.spec_effectivelyVerifiableInLimit_iff _).2 hl.2
  obtain ⟨ω, hc, hω⟩ := h (H4 E) (Bridge2.H4_nonempty E) ⟨M, hM⟩
  exact Bridge2.H4_excludesAll E ω hω hc

#print axioms Negative2.n02_spec_1a
