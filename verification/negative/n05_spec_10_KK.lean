import NegativeLemmas

/-! Deliberately wrong variant of `spec_10_KK`: "effectively" is dropped.
The variant is false (`Negative.n05_spec_10_KK`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_10_KK (f : ℕ → Bool) (hf : ¬ Computable f) :
    ¬ ∃ M : Method, VerifiesInLimit M (KK f) := by
  sorry

/-- The variant is false. -/
theorem Negative.n05_spec_10_KK : ¬ type_of% @spec_10_KK := by
  intro h
  obtain ⟨f, hf, -⟩ := Negative.exists_not_computable_ext []
  refine h f hf ((Bridge.spec_verifiableInLimit_iff _).2 ?_)
  rw [Bridge.spec_KK_eq]
  exact MachineSide.limitVerifiable_of_countable (Set.countable_singleton f)

#print axioms Negative.n05_spec_10_KK
