import NonVacuity4

/-! Deliberately wrong variant of `spec_19e`: the hypothesis is that some round is lost.
The variant is false (`Negative4.n07_spec_19e`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19e :
    EffectivelyRefutableWithCertainty {w : Behaviour | ∃ n, w n = false} := by
  sorry

/-- The variant is false. -/
theorem Negative4.n07_spec_19e : ¬ type_of% @spec_19e := by
  intro h
  obtain ⟨M, -, hM⟩ := h
  refine Bridge4.allWins_not_certain ⟨M, fun w => (hM w).symm.trans ?_ |>.symm⟩
  simp

#print axioms Negative4.n07_spec_19e
