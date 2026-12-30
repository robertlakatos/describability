import NegativeLemmas

/-! Deliberately wrong variant of `spec_10_KK`: the condition that f is not computable is dropped.
The variant is false (`Negative.n04_spec_10_KK`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_10_KK (f : ℕ → Bool) :
    ¬ EffectivelyVerifiableInLimit (KK f) := by
  sorry

/-- The variant is false. -/
theorem Negative.n04_spec_10_KK : ¬ type_of% @spec_10_KK := by
  intro h
  refine h (fun _ => false) ((Bridge.spec_effectivelyVerifiableInLimit_iff _).2 ?_)
  exact RandomJudge.effLimit_of_effRefutable
    ((Bridge.spec_effectivelyRefutableWithCertainty_iff _).1 Negative.refutable_zero)

#print axioms Negative.n04_spec_10_KK
