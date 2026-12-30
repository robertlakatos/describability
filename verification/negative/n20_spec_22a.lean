import NegativeLemmas

/-! Deliberately wrong variant of `spec_22a`: "not computable" is replaced by "computable".
The variant is false (`Negative.n20_spec_22a`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_22a : ∃ M : Method, Computable M ∧ VerifiesInLimit M K := by
  sorry

/-- The variant is false. -/
theorem Negative.n20_spec_22a : ¬ type_of% @spec_22a := by
  exact fun ⟨M, hc, hM⟩ => Negative.not_eff_K ⟨M, hc, hM⟩

#print axioms Negative.n20_spec_22a
