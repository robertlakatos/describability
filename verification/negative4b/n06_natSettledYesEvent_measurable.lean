import NonVacuity4b

/-! Deliberately wrong variant of `natSettledYesEvent_measurable`: the judge is an arbitrary map, without the condition that its verdicts are events.
The variant is false (`Negative4b.n06_natSettledYesEvent_measurable`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem natSettledYesEvent_measurable (v : List ℕ → Behaviour → Bool)
    (y : NatBehaviour) :
    MeasurableSet {r : Behaviour | ∃ N, ∀ n, N ≤ n → v (natPrefix y n) r = true} := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n06_natSettledYesEvent_measurable : ¬ type_of% @natSettledYesEvent_measurable := by
  intro h
  obtain ⟨M, hM⟩ := settles_not_measurable (α := ℕ)
  refine hM (fun _ => 0) ?_
  have := h (fun l r => M r l) fun _ => 0
  simp only [Bridge.spec_natPrefix_eq] at this
  exact this

#print axioms Negative4b.n06_natSettledYesEvent_measurable
