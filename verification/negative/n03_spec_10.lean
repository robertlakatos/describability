import NegativeLemmas

/-! Deliberately wrong variant of `spec_10`: the condition that H is non-empty is dropped.
The variant is false (`Negative.n03_spec_10`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_10 (H : Set Behaviour)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ EffectivelyVerifiableInLimit H ∧
      ¬ EffectivelyRefutableWithCertainty H := by
  sorry

/-- The variant is false. -/
theorem Negative.n03_spec_10 : ¬ type_of% @spec_10 := by
  intro h
  refine (h ∅ (fun _ h => h.elim) (by simp [Cardinal.continuum_pos])).1
    ⟨fun _ => false, Computable.const false, fun ω => ⟨fun h => h.elim, fun ⟨N, h⟩ => ?_⟩⟩
  exact absurd (h N le_rfl) Bool.false_ne_true

#print axioms Negative.n03_spec_10
