import Challenge
import Describability.MachineSide

/-!
# Version 3 of the specification cannot be used: machine-checked reasons

In version 3 of `Challenge.lean` (SHA-256 `b7dfe5df…388ccea`) the four concepts of testing are
placeholders: each of them is defined as `True`. This file proves that

* the placeholders hold for every hypothesis, and they are not equivalent to the concepts of the
  repository, so there is no bridge between the two;
* six of the specified statements are therefore false: `spec_1a`, `spec_1b`, `spec_2`, `spec_9`,
  `spec_10`, `spec_22b`;
* the other nineteen are proved by `trivial`, so a proof of them says nothing about the paper.

`type_of% spec_n` is the statement of `spec_n` exactly as it stands in `Challenge.lean`; its
`sorry` is not used. The statements of the paper itself are not refuted here: they are proved in
`Describability`.
-/

namespace V3Refuted

open Describability.CantorSpace Describability.MachineSide

/-- There is a behaviour that is not computable (`exists_not_recFn`). -/
theorem exists_not_K : ∃ ω : Behaviour, ¬ _root_.K ω := by
  obtain ⟨ω, _, h⟩ := exists_not_recFn (fun _ => 0) []
  exact ⟨ω, fun hω => h (Describability.Oracle.RecFn.of_computable _ hω)⟩

#print axioms V3Refuted.exists_not_K

/-- Every hypothesis satisfies all four placeholders. -/
theorem placeholders_hold (H : Set Behaviour) :
    verifiable_with_certainty H ∧ verifiable_in_the_limit H ∧
      effectively_verifiable_in_the_limit H ∧ effectively_refutable_with_certainty H :=
  ⟨trivial, trivial, trivial, trivial⟩

#print axioms V3Refuted.placeholders_hold

/-! ## The definitions are not equivalent to those of the repository -/

/-- The placeholder for "verifiable in the limit" is not the concept of the repository: ¬K. -/
theorem limit_not_equivalent :
    ¬ ∀ H : Set Cantor, verifiable_in_the_limit H ↔ LimitVerifiable H := fun h => by
  obtain ⟨M, hM⟩ := (h (Describability.CantorSpace.K)ᶜ).1 trivial
  exact thm2 ⟨M, fun ω => (hM ω).symm⟩

#print axioms V3Refuted.limit_not_equivalent

/-- The placeholder for "effectively verifiable in the limit" is not that of the repository: K. -/
theorem effLimit_not_equivalent :
    ¬ ∀ H : Set Cantor, effectively_verifiable_in_the_limit H ↔ EffLimitVerifiable H :=
  fun h => K_not_effLimitVerifiable ((h _).1 trivial)

#print axioms V3Refuted.effLimit_not_equivalent

/-- The placeholder for "verifiable with certainty" is not that of the repository: a single
non-computable behaviour is not verifiable with certainty, because that would give a computable
element (Theorem 1(a)). -/
theorem certainty_not_equivalent :
    ¬ ∀ H : Set Cantor, verifiable_with_certainty H ↔ SurelyVerifiable H := fun h => by
  obtain ⟨χ, hχ⟩ := exists_not_K
  obtain ⟨x, hx, hc⟩ := thm1a_computable {χ} ((h _).1 trivial) ⟨χ, rfl⟩
  exact hχ (by rw [← Set.mem_singleton_iff.1 hx]; exact hc)

#print axioms V3Refuted.certainty_not_equivalent

/-- The placeholder for "effectively refutable with certainty" is not that of the repository: a
single non-computable behaviour is not effectively refutable. -/
theorem effRefutable_not_equivalent :
    ¬ ∀ H : Set Cantor, effectively_refutable_with_certainty H ↔ EffSurelyRefutable H := fun h => by
  obtain ⟨χ, hχ⟩ := exists_not_K
  exact (cor10_singleton χ hχ).2 ((h {χ}).1 trivial)

#print axioms V3Refuted.effRefutable_not_equivalent

/-! ## Six specified statements are false -/

/-- The statement `spec_1a` is false. -/
theorem not_spec_1a : ¬ type_of% spec_1a := fun h => by
  obtain ⟨χ, hχ⟩ := exists_not_K
  obtain ⟨ω, hω, hc⟩ := h {χ} ⟨χ, rfl⟩ trivial
  exact hχ (Set.mem_singleton_iff.1 hω ▸ hc)

#print axioms V3Refuted.not_spec_1a

/-- The statement `spec_1b` is false. -/
theorem not_spec_1b : ¬ type_of% spec_1b := fun h => h.1 trivial

#print axioms V3Refuted.not_spec_1b

/-- The statement `spec_2` is false. -/
theorem not_spec_2 : ¬ type_of% spec_2 := fun h => h trivial

#print axioms V3Refuted.not_spec_2

/-- The statement `spec_9` is false: one non-computable behaviour is not continuum many. -/
theorem not_spec_9 : ¬ type_of% spec_9 := fun h => by
  obtain ⟨χ, hχ⟩ := exists_not_K
  have hc := h {χ} ⟨χ, rfl⟩ (fun ω hω => Set.mem_singleton_iff.1 hω ▸ hχ) (Or.inl trivial)
  rw [Cardinal.mk_singleton] at hc
  exact absurd hc (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).ne

#print axioms V3Refuted.not_spec_9

/-- The statement `spec_10` is false, with the same behaviour. -/
theorem not_spec_10 : ¬ type_of% spec_10 := fun h => by
  obtain ⟨χ, hχ⟩ := exists_not_K
  refine (h {χ} ⟨χ, rfl⟩ (fun ω hω => Set.mem_singleton_iff.1 hω ▸ hχ) ?_).1 trivial
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum

#print axioms V3Refuted.not_spec_10

/-- The statement `spec_22b` is false. -/
theorem not_spec_22b : ¬ type_of% spec_22b := fun h => h trivial

#print axioms V3Refuted.not_spec_22b

/-! ## The other nineteen are proved by `trivial` -/

/-- `spec_22a` holds only because the placeholder is `True`; the other eighteen are `True`. -/
theorem trivially_true :
    type_of% spec_22a ∧ type_of% spec_3 ∧ type_of% spec_4a ∧ type_of% spec_5 ∧ type_of% spec_6 ∧
    type_of% spec_7a ∧ type_of% spec_8 ∧ type_of% spec_11 ∧ type_of% spec_12 ∧ type_of% spec_13 ∧
    type_of% spec_14 ∧ type_of% spec_15 ∧ type_of% spec_16 ∧ type_of% spec_17 ∧ type_of% spec_18 ∧
    type_of% spec_19a ∧ type_of% spec_19b ∧ type_of% spec_20 ∧ type_of% spec_21a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact trivial

#print axioms V3Refuted.trivially_true

end V3Refuted
