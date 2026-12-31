import NonVacuity6b

/-! Deliberately wrong variant of `spec_15_W`: the complement of W is not Σ¹₁ either. The variant is
false (`Negative6b.n01_spec_15_W`), and Comparator must reject it. -/

open Part6
open Classical in
/-- Wrong on purpose. -/
theorem Part6.spec_15_W :
    Pi11Complete W ∧ ¬ Sigma11Definable Wᶜ ∧ ¬ Delta11Definable W ∧
      ¬ Hyperarithmetical (fun n => if n ∈ W then 1 else 0) ∧
      ¬ HasEffectivelyRefutableWitnessFormat (fun n => if n ∈ W then 1 else 0) ∧
      ¬ HasEffectivelyLimitWitnessFormat (fun n => if n ∈ W then 1 else 0) := by
  sorry

/-- The variant is false: W is Π¹₁. -/
theorem Negative6b.n01_spec_15_W : ¬ type_of% @Part6.spec_15_W := by
  intro h
  exact h.2.1 h.1.1

#print axioms Negative6b.n01_spec_15_W
