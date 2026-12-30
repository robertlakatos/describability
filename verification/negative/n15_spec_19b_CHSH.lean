import NegativeLemmas

/-! Deliberately wrong variant of `spec_19b_CHSH`: the condition that the model is computable is dropped.
The variant is false (`Negative.n15_spec_19b_CHSH`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_19b_CHSH (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 2 Bool Bool (Bool × Bool),
      WinsEveryRound chshGame z M) ↔ ¬ Unguessable z := by
  sorry

/-- The variant is false. -/
theorem Negative.n15_spec_19b_CHSH : ¬ type_of% @spec_19b_CHSH := by
  intro h
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  obtain ⟨A, hA⟩ := Bell.local_nonmachine_wins Bell.chsh_critical
    ⟨(false, false), (true, true), by decide⟩ z
  refine (h z).1 ⟨fun l => Bridge.table₂.symm (A l), fun n => ?_⟩ hz
  rw [Bridge.spec_chshGame_eq, Equiv.apply_symm_apply, Bridge.spec_questionHistory_eq]
  exact hA n

#print axioms Negative.n15_spec_19b_CHSH
