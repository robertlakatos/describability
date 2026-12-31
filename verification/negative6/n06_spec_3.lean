import NonVacuity6

/-! Deliberately wrong variant of `spec_3`: the constant is 0 for every formal system. The variant is
false (`Negative6.n06_spec_3`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.spec_3 (F : ComplexityFormalSystem) :
    ∀ x : List Bool, ¬ F.provesGreater x 0 := by
  sorry

/-- The variant is false: a formal system that proves KC(x) > 0 for the empty x. -/
theorem Negative6.n06_spec_3 : ¬ type_of% @Part6.spec_3 := by
  intro h
  exact h Bridge6.oneTheorem [] ⟨rfl, rfl⟩

#print axioms Negative6.n06_spec_3
