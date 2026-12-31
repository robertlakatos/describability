import NonVacuity3

/-! Deliberately wrong variant of `spec_18c`: the oracle is ignored on the right-hand side.
The variant is false (`Negative3.n20_spec_18c`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18c (x : NatBehaviour) (χ : Behaviour) :
    (RelRefutesWithCertainty x {χ} ∨ RelVerifiesInLimit x {χ}) ↔
      Computable χ := by
  sorry

/-- The variant is false. -/
theorem Negative3.n20_spec_18c : ¬ type_of% @spec_18c := by
  intro h
  obtain ⟨χ, hχ⟩ := NonVacuity3.exists_not_computable
  obtain ⟨x, hx⟩ := NonVacuity3.exists_from χ
  exact hχ ((h x χ).1 (.inl ((Bridge3.relRefutable_iff x _).2
    ((Describability.Oracle.singleton_refutable_iff x χ).2
      ((Bridge3.oracleComputableFrom_iff x χ).1 hx)))))

#print axioms Negative3.n20_spec_18c
