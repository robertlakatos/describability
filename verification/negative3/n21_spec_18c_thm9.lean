import NonVacuity3

/-! Deliberately wrong variant of `spec_18c_thm9`: H contains nothing computable, but perhaps something computable from x.
The variant is false (`Negative3.n21_spec_18c_thm9`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_18c_thm9 (x : NatBehaviour) (H : Set Behaviour)
    (hne : H.Nonempty)
    (hnoX : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : RelVerifiesInLimit x H ∨ RelRefutesWithCertainty x H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- The variant is false. -/
theorem Negative3.n21_spec_18c_thm9 : ¬ type_of% @spec_18c_thm9 := by
  intro h
  obtain ⟨χ, hχ⟩ := NonVacuity3.exists_not_computable
  obtain ⟨x, hx⟩ := NonVacuity3.exists_from χ
  exact absurd (NonVacuity3.mk_singleton_lt χ) (not_lt.2 (h x {χ} (Set.singleton_nonempty _)
    (fun _ hω => Set.mem_singleton_iff.1 hω ▸ hχ) (.inr ((Bridge3.relRefutable_iff x _).2
      ((Describability.Oracle.singleton_refutable_iff x χ).2
        ((Bridge3.oracleComputableFrom_iff x χ).1 hx))))))

#print axioms Negative3.n21_spec_18c_thm9
