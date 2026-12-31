import NonVacuity6

/-! Deliberately wrong variant of `nonempty_ComplexityFormalSystem`: the formal system proves KC(x) > c for some x, for every c. The variant is
false (`Negative6.n05_nonempty_ComplexityFormalSystem`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.nonempty_ComplexityFormalSystem :
    ∃ F : ComplexityFormalSystem, ∀ c, ∃ x, F.provesGreater x c := by
  sorry

/-- The variant is false: this is what Theorem 3 excludes. -/
theorem Negative6.n05_nonempty_ComplexityFormalSystem : ¬ type_of% @Part6.nonempty_ComplexityFormalSystem := by
  rintro ⟨F, hF⟩
  obtain ⟨c, hc⟩ := Bridge6.berry F
  obtain ⟨x, hx⟩ := hF c
  exact hc x hx

#print axioms Negative6.n05_nonempty_ComplexityFormalSystem
