import NegativeLemmas

/-! Deliberately wrong variant of `spec_2`: "not computable" is replaced by "computable".
The variant is false (`Negative.n01_spec_2`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_2 :
    ¬ ∃ M : Method, VerifiesInLimit M {ω : Behaviour | ω ∈ K} := by
  sorry

/-- The variant is false. -/
theorem Negative.n01_spec_2 : ¬ type_of% @spec_2 := by
  exact fun h => h Negative.exists_method_K

#print axioms Negative.n01_spec_2
