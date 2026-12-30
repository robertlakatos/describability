import NegativeLemmas

/-! Deliberately wrong variant of `settledYesEvent_measurable`: the condition that the verdicts are events is dropped.
The variant is false (`Negative.n17_settledYesEvent`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem settledYesEvent_measurable (verdict : List Bool → Behaviour → Bool) (ω : Behaviour) :
    MeasurableSet {r : Behaviour | ∃ N, ∀ n, N ≤ n → verdict (boolPrefix ω n) r = true} := by
  sorry

/-- The variant is false. -/
theorem Negative.n17_settledYesEvent : ¬ type_of% @settledYesEvent_measurable := by
  intro h
  obtain ⟨M, hM⟩ := RandomJudge.settles_not_measurable (α := Bool)
  refine hM (fun _ => false) ?_
  have := h (fun l r => M r l) fun _ => false
  simp only [Bridge.boolPrefix_eq_prefN] at this
  exact this

#print axioms Negative.n17_settledYesEvent
