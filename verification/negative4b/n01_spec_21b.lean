import NonVacuity4b

/-! Deliberately wrong variant of `spec_21b`: the bound is strict (p < 1/2 for p ≤ 1/2).
The variant is false (`Negative4b.n01_spec_21b`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_21b (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ J : RandomizedMethod, VerifiesWithReliability μ J Kᶜ p) ↔ p < 1 / 2 := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n01_spec_21b : ¬ type_of% @spec_21b := by
  intro h
  have := (h _ Negative.fair (1 / 2) (by norm_num) (by norm_num)).1
    ((Bridge4b.spec_twoSided_iff Kᶜ (1 / 2)).2 (twoSided_notK_iff.2 le_rfl))
  exact lt_irrefl _ this

#print axioms Negative4b.n01_spec_21b
