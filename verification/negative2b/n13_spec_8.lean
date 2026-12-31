import NonVacuity2b

/-! Deliberately wrong variant of `spec_8`: the branch need not be isolated.
The variant is false (`Negative2b.n13_spec_8`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_8 (T : List Bool → Bool) (hcomp : Computable T)
    (htree : IsBinaryTree T) (x : Behaviour)
    (hbranch : x ∈ TreeBranches T) :
    Computable x := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n13_spec_8 : ¬ type_of% @spec_8 := by
  intro h
  obtain ⟨x, hx⟩ := NonVacuity2b.exists_not_computable
  exact hx (h (fun _ => true) (Computable.const true) NonVacuity2b.tree_examples.1 x
    (NonVacuity2b.fullTree_branches x).1)

#print axioms Negative2b.n13_spec_8
