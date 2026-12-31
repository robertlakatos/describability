import Bridge6Print

/-! Deliberately wrong variant of `exists_universal_program_for_string`: the program is not longer than the string. The variant is
false (`Negative6.n04_exists_universal_program_for_string`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.exists_universal_program_for_string (x : List Bool) :
    ∃ n, ∃ p : BinaryProgram, p.length = n ∧ n ≤ x.length ∧ UniversalMachinePrints p x := by
  sorry

/-- The variant is false: the empty description prints nothing, not even the empty string. -/
theorem Negative6.n04_exists_universal_program_for_string : ¬ type_of% @Part6.exists_universal_program_for_string := by
  intro h
  obtain ⟨_, p, rfl, hp, hx⟩ := h []
  obtain rfl : p = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hp)
  exact Machine6.not_prints_nil [] hx

#print axioms Negative6.n04_exists_universal_program_for_string
