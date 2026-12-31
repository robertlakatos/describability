import NonVacuity3

/-! Deliberately wrong variant of `spec_18a`: every oracle, not some oracle, makes the test effective.
The variant is false (`Negative3.n18_spec_18a`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18a (H : Set Behaviour) :
    ((∃ M : Method, VerifiesWithCertainty M H) ↔
      ∀ x : NatBehaviour, RelVerifiesWithCertainty x H) ∧
    ((∃ M : Method, VerifiesInLimit M H) ↔
      ∀ x : NatBehaviour, RelVerifiesInLimit x H) ∧
    ((∃ M : Method, VerifiesWithCertainty M Hᶜ) ↔
      ∀ x : NatBehaviour, RelRefutesWithCertainty x H) := by
  sorry

/-- The variant is false. -/
theorem Negative3.n18_spec_18a : ¬ type_of% @spec_18a := by
  intro h
  obtain ⟨χ, hχ⟩ := NonVacuity3.exists_not_from fun _ => 0
  obtain ⟨x, hx⟩ := NonVacuity3.exists_from χ
  have h1 := (h {χ}).2.2.1 (((Bridge3.relRefutable_iff x _).2
    ((Describability.Oracle.singleton_refutable_iff x χ).2
      ((Bridge3.oracleComputableFrom_iff x χ).1 hx))).imp fun _ h => h.2) fun _ => 0
  exact hχ ((Bridge3.oracleComputableFrom_iff _ χ).2 ((Describability.Oracle.singleton_refutable_iff _ χ).1
    ((Bridge3.relRefutable_iff _ _).1 h1)))

#print axioms Negative3.n18_spec_18a
