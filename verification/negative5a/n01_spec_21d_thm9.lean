import NonVacuity5a

/-! Deliberately wrong variant of `spec_21d_thm9`: reliability 1/2 is enough. The variant is false
(`Negative5a.n01_spec_21d_thm9`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem Part5.spec_21d_thm9 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (p : ℝ) (hp : 1 / 2 ≤ p) (J : RandomizedMethod)
    (hcomp : ComputableRandomizedMethod J)
    (hver : VerifiesWithReliability μ J H p) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- The variant is false: the toss of a coin verifies a singleton with reliability 1/2. -/
theorem Negative5a.n01_spec_21d_thm9 : ¬ type_of% @Part5.spec_21d_thm9 := by
  intro h
  obtain ⟨μ, H, hμ, hne, hex, hsmall⟩ := NonVacuity5a.hyp_spec_21d_cor10
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hμ
  obtain ⟨J, hJ, hv⟩ := (Bridge4b.spec_effTwoSided_iff H (1 / 2)).2 (RandomJudge.twoSided_trivial le_rfl H)
  exact absurd (h _ hμ H hne hex _ le_rfl J hJ hv) (not_le.2 hsmall)

#print axioms Negative5a.n01_spec_21d_thm9
