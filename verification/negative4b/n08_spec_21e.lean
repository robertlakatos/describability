import NonVacuity4b

/-! Deliberately wrong variant of `spec_21e`: the passive judge does not look at the coins.
The variant is false (`Negative4b.n08_spec_21e`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_21e (J : RandomizedQuestioningJudge) :
    ∃ P : Method, ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P (boolPrefix ω n) = true) := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n08_spec_21e : ¬ type_of% @spec_21e := by
  intro h
  obtain ⟨P, hP⟩ := h NonVacuity4b.orderJudge
  have h1 := (hP (fun _ => true) fun _ => true).1 ⟨0, fun _ _ => rfl⟩
  obtain ⟨N, hN⟩ := (hP (fun _ => true) fun _ => false).2 h1
  exact Bool.noConfusion (hN N le_rfl)

#print axioms Negative4b.n08_spec_21e
