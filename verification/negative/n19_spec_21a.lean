import NegativeLemmas

/-! Deliberately wrong variant of `spec_21a`: the effective half no longer asks for a computable judge.
The variant is false (`Negative.n19_spec_21a`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_21a (μ : MeasureTheory.Measure Behaviour)
    (hfair : IsFairCoinMeasure μ)
    (J : RandomizedMethod) (H : Set Behaviour)
    (a b : ℝ) (hab : a < b)
    (hinside : ∀ ω, ω ∈ H → b ≤ ProbabilityOfYes μ J ω)
    (houtside : ∀ ω, ω ∉ H → ProbabilityOfYes μ J ω ≤ a) :
    (∃ M : Method, VerifiesInLimit M H) ∧
      (∃ M : Method, Computable M ∧ VerifiesInLimit M H) := by
  sorry

/-- The variant is false. -/
theorem Negative.n19_spec_21a : ¬ type_of% @spec_21a := by
  intro h
  obtain ⟨M, hM⟩ := Negative.exists_method_K
  refine Negative.not_eff_K (h (coin half) Negative.fair (Negative.judge M) K 0 1 zero_lt_one
    (fun ω hω => ?_) fun ω hω => ?_).2
  · exact ((Negative.judge_prob M ω).1 ((hM ω).1 hω)).ge
  · exact ((Negative.judge_prob M ω).2 fun hy => hω ((hM ω).2 hy)).le

#print axioms Negative.n19_spec_21a
