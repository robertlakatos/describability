import NonVacuity6b

/-! Deliberately wrong variant of `spec_22d_halting`: the empty oracle is high. The variant is
false (`Negative6b.n05_spec_22d_halting`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.spec_22d_halting : Part6.HighOracle EmptyOracle := by
  sorry

/-- The variant is false: a computable oracle is not high. -/
theorem Negative6b.n05_spec_22d_halting : ¬ type_of% @Part6.spec_22d_halting := by
  exact NonVacuity6b.high_examples.2

#print axioms Negative6b.n05_spec_22d_halting
