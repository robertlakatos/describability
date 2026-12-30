import NegativeLemmas

/-! Deliberately wrong variant of `spec_21a`: the condition a < b is dropped.
The variant is false (`Negative.n18_spec_21a`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_21a (μ : MeasureTheory.Measure Behaviour)
    (hfair : IsFairCoinMeasure μ)
    (J : RandomizedMethod) (H : Set Behaviour)
    (a b : ℝ)
    (hinside : ∀ ω, ω ∈ H → b ≤ ProbabilityOfYes μ J ω)
    (houtside : ∀ ω, ω ∉ H → ProbabilityOfYes μ J ω ≤ a) :
    (∃ M : Method, VerifiesInLimit M H) ∧
      (ComputableRandomizedMethod J →
        ∃ M : Method, Computable M ∧ VerifiesInLimit M H) := by
  sorry

/-- The variant is false. -/
theorem Negative.n18_spec_21a : ¬ type_of% @spec_21a := by
  intro h
  -- with a = 1 and b = 0 every hypothesis satisfies the conditions; take the complement of K
  have hp := Negative.judge_prob fun _ => true
  have h1 : ∀ ω, ProbabilityOfYes (coin half) (Negative.judge fun _ => true) ω = 1 := fun ω =>
    (hp ω).1 ⟨0, fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ := (h (coin half) Negative.fair (Negative.judge fun _ => true)
    {ω : Behaviour | ω ∉ K} 1 0 (fun ω _ => by rw [h1]; exact zero_le_one)
    fun ω _ => (h1 ω).le).1
  exact CantorSpace.thm2 ⟨M, fun ω => ((Bridge.spec_verifiesInLimit_iff M _).1 hM ω).symm⟩

#print axioms Negative.n18_spec_21a
