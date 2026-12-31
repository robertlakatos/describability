import NonVacuity4b

/-! Deliberately wrong variant of `spec_21b_trivial`: the hypothesis p ≤ 1/2 is weakened to p ≤ 1.
The variant is false (`Negative4b.n03_spec_21b_trivial`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_21b_trivial (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (p : ℝ) (hp0 : 0 ≤ p) (hpHalf : p ≤ 1) :
    VerifiesWithReliability μ SingleCoinTossJudge H p := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n03_spec_21b_trivial : ¬ type_of% @spec_21b_trivial := by
  intro h
  exact NonVacuity4b.verifiesWithReliability_examples.2
    (h _ Negative.fair K 1 (by norm_num) le_rfl)

#print axioms Negative4b.n03_spec_21b_trivial
