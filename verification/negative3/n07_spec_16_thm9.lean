import NonVacuity3

/-! Deliberately wrong variant of `spec_16_thm9`: the judge need not be computable.
The variant is false (`Negative3.n07_spec_16_thm9`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_16_thm9 (H : Set Behaviour) (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : (∃ J : QuestioningJudge Bool, QuestioningVerifiesInLimit J H) ∨
      (∃ J : QuestioningJudge Bool, QuestioningRefutesWithCertainty J H)) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- The variant is false. -/
theorem Negative3.n07_spec_16_thm9 : ¬ type_of% @spec_16_thm9 := by
  intro h
  obtain ⟨χ, hχ⟩ := NonVacuity3.exists_not_computable
  exact absurd (NonVacuity3.mk_singleton_lt χ) (not_lt.2 (h {χ} (Set.singleton_nonempty _)
    (fun _ hω => Set.mem_singleton_iff.1 hω ▸ hχ) (.inr (NonVacuity3.singleton_refutable χ))))

#print axioms Negative3.n07_spec_16_thm9
