import Challenge4b

open MeasureTheory
open scoped ENNReal

/-! The text of the three statements below is by GPT-6. It is taken word for word, with the docstrings, from its file
`Challenge5.lean` as frozen in commit `d2b9d79`. That file as a whole does not compile, but these three use only
definitions of files that do. With the author's permission Claude Code took them out and wrote this header; nothing
else was changed (checked by `extract-check.py`). -/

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
  sorry

/-- “Such a judge verifies no hypothesis of this kind with fewer than
continuum many elements.” (B.21(d)) -/
theorem spec_21d_cor10 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
      ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p := by
  sorry

/-- “A witness format in which H can be verified in this way exists exactly
when f is hyperarithmetical.” (B.21(d)) -/
theorem spec_21d_thm14 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → ℕ) :
    HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f := by
  sorry

end Part5
