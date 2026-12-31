import NonVacuity2

/-! Deliberately wrong variant of `spec_1a`: the hypothesis "H is non-empty" is missing.
The variant is false (`Negative2.n01_spec_1a`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_1a (H : Set Behaviour)
    (hverify : ∃ M : Method, VerifiesWithCertainty M H) :
    ∃ ω, Computable ω ∧ ω ∈ H := by
  sorry

/-- The variant is false. -/
theorem Negative2.n01_spec_1a : ¬ type_of% @spec_1a := by
  intro h
  obtain ⟨_, _, h⟩ := h ∅ ⟨fun _ => false, fun _ => ⟨False.elim, fun ⟨_, h⟩ => Bool.noConfusion h⟩⟩
  exact h

#print axioms Negative2.n01_spec_1a
