import NonVacuity4b

/-! Deliberately wrong variant of `spec_21d_fails`: probability one is replaced by a reliability p > 1/2.
The variant is false (`Negative4b.n07_spec_21d_fails`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_21d_fails (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    ∃ χ : Behaviour, ¬ Computable χ ∧
      ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        ∃ p : ℝ, 1 / 2 < p ∧ VerifiesWithReliability μ J {χ} p := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n07_spec_21d_fails : ¬ type_of% @spec_21d_fails := by
  intro h
  obtain ⟨χ, hχ, J, hJ, p, hp, hv⟩ := h _ Negative.fair
  have hp1 : p ≤ 1 := (hv.1 χ rfl).trans (measureReal_le_one (μ := coin half))
  exact (CantorSpace.cor10_singleton χ hχ).1 ((effTwoSided_iff hp hp1 {χ}).1
    ((Bridge4b.spec_effTwoSided_iff {χ} p).1 ⟨J, hJ, hv⟩))

#print axioms Negative4b.n07_spec_21d_fails
