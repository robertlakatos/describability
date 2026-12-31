import NonVacuity6

/-! Deliberately wrong variant of `spec_3_data`: the constant does not depend on the formal system and is 0. The variant is
false (`Negative6.n07_spec_3_data`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.spec_3_data (F : ComplexityFormalSystem) :
    ∀ ω : Behaviour, ∀ n : ℕ,
      ¬ F.provesGreater (boolPrefix ω n) 0 := by
  sorry

/-- The variant is false: the data of length 0, and a formal system that proves KC(x) > 0 for the empty x. -/
theorem Negative6.n07_spec_3_data : ¬ type_of% @Part6.spec_3_data := by
  intro h
  exact h Bridge6.oneTheorem (fun _ => true) 0 ⟨rfl, rfl⟩

#print axioms Negative6.n07_spec_3_data
