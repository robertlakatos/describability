import NegativeLemmas

/-! Deliberately wrong variant of `spec_9`: the condition that H excludes every machine is dropped.
The variant is false (`Negative.n02_spec_9`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_9 (H : Set Behaviour)
    (hne : H.Nonempty)
    (htestable : EffectivelyVerifiableInLimit H ∨
      EffectivelyRefutableWithCertainty H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- The variant is false. -/
theorem Negative.n02_spec_9 : ¬ type_of% @spec_9 := by
  intro h
  have := h (KK fun _ => false) ⟨_, fun _ => rfl⟩ (Or.inr Negative.refutable_zero)
  rw [Bridge.spec_KK_eq, Cardinal.mk_singleton] at this
  exact absurd this (not_le.2 (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))

#print axioms Negative.n02_spec_9
