import NonVacuity3

/-! Deliberately wrong variant of `spec_18b`: it speaks of the computable sequences, not of the others.
The variant is false (`Negative3.n19_spec_18b`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18b :
    ∀ x : NatBehaviour,
      ¬ RelVerifiesInLimit x {ω : Behaviour | Computable ω} ∧
      ¬ ∃ M : Method, VerifiesInLimit M
        {ω : Behaviour | ¬ OracleComputableFrom x (fun n : ℕ => ω n)} := by
  sorry

/-- The variant is false. -/
theorem Negative3.n19_spec_18b : ¬ type_of% @spec_18b := by
  intro h
  obtain ⟨x, hx⟩ := (Describability.Oracle.limit_iff_exists_oracle _).1
    Describability.MachineSide.K_limitVerifiable
  exact (h x).1 ((Bridge3.relLimit_iff x _).2 hx)

#print axioms Negative3.n19_spec_18b
