import NonVacuity2b

/-! Deliberately wrong variant of `spec_8`: the tree need not be computable.
The variant is false (`Negative2b.n14_spec_8`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_8 (T : List Bool → Bool)
    (htree : IsBinaryTree T) (x : Behaviour)
    (hbranch : x ∈ TreeBranches T) (hisolated : IsIsolatedBranch T x) :
    Computable x := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n14_spec_8 : ¬ type_of% @spec_8 := by
  intro h
  obtain ⟨x, hx⟩ := NonVacuity2b.exists_not_computable
  obtain ⟨h1, h2, h3⟩ := NonVacuity2b.pathTree_spec x
  exact hx (h _ h1 x h2 h3)

#print axioms Negative2b.n14_spec_8
