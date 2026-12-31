import NonVacuity4b

/-!
# The specified statements of Theorem 21(d), proved

The statements are word for word those of `Challenge5a.lean`; they use the definitions copied in `Bridge.lean` and
`Bridge4b.lean`. The proofs go through these bridges to `RandomJudge.random_thm9` and, by
`NonVacuity4b.limitFormat_iff`, to Theorem 14.
-/

open MeasureTheory
open scoped ENNReal

namespace Part5

/-- “A randomized judge verifies a nonempty hypothesis with no computable
element with reliability p>1/2 only if it has continuum many behaviours.”
(B.21(d)) -/
theorem spec_21d_thm9 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (p : ℝ) (hp : 1 / 2 < p) (J : RandomizedMethod)
    (hcomp : ComputableRandomizedMethod J)
    (hver : VerifiesWithReliability μ J H p) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  obtain ⟨ω, hω⟩ := hH
  have hp1 : p ≤ 1 := (hver.1 ω hω).trans measureReal_le_one
  exact (Describability.RandomJudge.random_thm9 hp hp1
    ((Bridge4b.spec_effTwoSided_iff H p).1 ⟨J, hcomp, hver⟩) ⟨ω, hω⟩ hno).ge

#print axioms Part5.spec_21d_thm9

/-- “Such a judge verifies no hypothesis of this kind with fewer than
continuum many elements.” (B.21(d)) -/
theorem spec_21d_cor10 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
      ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p :=
  fun ⟨p, hp, J, hJ, hv⟩ => absurd (spec_21d_thm9 μ hfair H hH hno p hp J hJ hv) (not_le.2 hsmall)

#print axioms Part5.spec_21d_cor10

/-- “A witness format in which H can be verified in this way exists exactly
when f is hyperarithmetical.” (B.21(d)) -/
theorem spec_21d_thm14 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → ℕ) :
    HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact NonVacuity4b.limitFormat_iff f

#print axioms Part5.spec_21d_thm14

end Part5
