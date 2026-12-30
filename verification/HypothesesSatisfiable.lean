import NegativeLemmas

/-!
# The hypotheses of the specified theorems can be satisfied

A theorem whose hypotheses contradict each other says nothing. For every specified theorem with
hypotheses there is an example here that satisfies all of them. Unlike `NonVacuity.lean`, this file
uses the bridges and theorems of the repository.
-/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

namespace Satisfiable

/-- `spec_9`: the complete, consistent extensions of arithmetic, a non-empty hypothesis without a machine that is testable in both ways. -/
theorem hyp_spec_9 : ∃ H : Set Behaviour, H.Nonempty ∧ (∀ ω, ω ∈ H → ¬ Computable ω) ∧
    EffectivelyVerifiableInLimit H ∧ EffectivelyRefutableWithCertainty H := by
  obtain ⟨h1, h2, -, h3⟩ := prop12_H4
  exact ⟨H4, H4_nonempty, h1, (Bridge.spec_effectivelyVerifiableInLimit_iff _).2 h3,
    (Bridge.spec_effectivelyRefutableWithCertainty_iff _).2 h2⟩

#print axioms Satisfiable.hyp_spec_9

/-- `spec_10` and `spec_10_KK`: a single non-computable behaviour. -/
theorem hyp_spec_10 : ∃ (f : ℕ → Bool) (H : Set Behaviour), ¬ Computable f ∧ H = KK f ∧
    H.Nonempty ∧ (∀ ω, ω ∈ H → ¬ Computable ω) ∧ Cardinal.mk H < Cardinal.continuum := by
  obtain ⟨f, hf, -⟩ := Negative.exists_not_computable_ext []
  refine ⟨f, KK f, hf, rfl, ⟨f, fun _ => rfl⟩, fun ω hω => ?_, ?_⟩
  · rwa [funext hω]
  · rw [Bridge.spec_KK_eq, Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum

#print axioms Satisfiable.hyp_spec_10

/-- `spec_19a` and `spec_19b`: a game with both conditions, an unguessable input and a local model
that wins every round (it is not computable). -/
theorem hyp_spec_19 : ∃ (z : ℕ → Bool × Bool) (M : LocalModel 2 Bool Bool (Bool × Bool)),
    (∀ t, ∃ q, chshGame t q = false) ∧ (∀ q, ∃ t, ∀ q', q' ≠ q → chshGame t q' = true) ∧
      Unguessable z ∧ WinsEveryRound chshGame z M := by
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  obtain ⟨A, hA⟩ := Bell.local_nonmachine_wins Bell.chsh_critical
    ⟨(false, false), (true, true), by decide⟩ z
  refine ⟨z, fun l => Bridge.table₂.symm (A l), by decide, by decide, hz, fun n => ?_⟩
  rw [Bridge.spec_chshGame_eq, Equiv.apply_symm_apply, Bridge.spec_questionHistory_eq]
  exact hA n

#print axioms Satisfiable.hyp_spec_19

/-- `spec_19a_GHZ`: three separate devices that win every round on an unguessable input. -/
theorem hyp_spec_19a_GHZ : ∃ (z : ℕ → Bool × Bool) (D : GHZDevices),
    Unguessable z ∧ GHZDevicesWinEveryRound D z := by
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  refine ⟨z, ![fun _ _ => false, fun _ _ => false,
    fun l _ => (z l.length).1 || (z l.length).2], hz, fun n => ?_⟩
  simp [ghzDeviceHistory, boolXor]

#print axioms Satisfiable.hyp_spec_19a_GHZ

/-- `spec_21a`: a fair coin, a judge, thresholds 0 < 1 and the hypothesis K. -/
theorem hyp_spec_21a : ∃ (μ : Measure Behaviour) (J : RandomizedMethod),
    IsFairCoinMeasure μ ∧ (∀ ω, ω ∈ K → 1 ≤ ProbabilityOfYes μ J ω) ∧
      ∀ ω, ω ∉ K → ProbabilityOfYes μ J ω ≤ 0 := by
  obtain ⟨M, hM⟩ := Negative.exists_method_K
  exact ⟨coin half, Negative.judge M, Negative.fair,
    fun ω hω => ((Negative.judge_prob M ω).1 ((hM ω).1 hω)).ge,
    fun ω hω => ((Negative.judge_prob M ω).2 fun hy => hω ((hM ω).2 hy)).le⟩

#print axioms Satisfiable.hyp_spec_21a

/-- `spec_22b`, second half: a computable method that says yes from some point on on every
computable behaviour. -/
theorem hyp_spec_22b : ∃ M : Method, Computable M ∧ ∀ ω, Computable ω → EventuallySaysYes M ω :=
  ⟨fun _ => true, Computable.const true, fun _ _ => ⟨0, fun _ _ => rfl⟩⟩

#print axioms Satisfiable.hyp_spec_22b

end Satisfiable
