import Bridge4bJudges

/-!
# The false statement of `Challenge4b.lean`

`spec_21d` transfers Theorem 9 and Corollary 10 to hypotheses whose complement is verified in the
limit with reliability p, where the paper speaks of refutation with certainty. In this form they are
false. `Refuted2.lean` shows the same for copies of the definitions; here the definitions are
those that Comparator compares with the specification.
-/

open MeasureTheory
open scoped ENNReal

namespace Refuted4b

/-- The statement of `spec_21d` is false, because its first part is. Counterexample: the hypothesis H3 of Proposition 12
has one element, which is not computable, and its complement is verified in the limit by a computable method
without coins. Label: refutation of a specified statement (from Proposition 12, `prop12_H3_arith`). -/
theorem spec_21d_false : ¬ ∀ (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ),
    (∀ H : Set Behaviour, H.Nonempty → ExcludesEveryMachine H →
      ((∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p) ∨
       (∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J Hᶜ p)) →
      Cardinal.continuum ≤ Cardinal.mk H) ∧
    (∀ H : Set Behaviour, H.Nonempty → ExcludesEveryMachine H →
      Cardinal.mk H < Cardinal.continuum →
      (¬ EffectivelyVerifiableInLimit H) ∧
      (¬ EffectivelyRefutableWithCertainty H) ∧
      (¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p) ∧
      (¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J Hᶜ p)) ∧
    (∀ f : ℕ → ℕ,
      (HasRandomizedNatRefutableWitnessFormat μ f ↔ Hyperarithmetical f) ∧
      (HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f)) ∧
    (∃ χ : Behaviour, ¬ Computable χ ∧
      ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω = χ) := by
  intro h
  obtain ⟨hex, -, hlim, -⟩ := Describability.prop12_H3_arith
  obtain ⟨M, hM, hMH⟩ := (Bridge.spec_effectivelyVerifiableInLimit_iff _).2 hlim
  have hc := (h _ Negative.fair).1 (Describability.CantorSpace.H3 Describability.Rpi)
    (Set.singleton_nonempty _) ((Bridge.spec_excludes_iff _).2 hex)
    (Or.inr ⟨1, by norm_num, Negative.judge M, ?_, ?_, ?_⟩)
  · rw [Describability.CantorSpace.H3, Cardinal.mk_singleton] at hc
    exact absurd (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum) (not_lt.2 hc)
  · exact ⟨fun _ => some 0, fun p => some (M p.1), Computable.const _,
      Computable.option_some.comp (hM.comp Computable.fst), fun _ _ _ _ _ hq => hq,
      fun _ _ _ _ _ hv => hv, fun _ _ => ⟨0, rfl⟩, fun _ _ => ⟨0, rfl⟩⟩
  · intro ω hω
    exact ((Negative.judge_prob M ω).1 ((hMH ω).1 hω)).ge
  · intro ω hω
    simpa using ((Negative.judge_prob M ω).2 fun hy => hω ((hMH ω).2 hy)).le

#print axioms Refuted4b.spec_21d_false

end Refuted4b
