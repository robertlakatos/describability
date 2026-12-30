import NegativeLemmas

/-! Deliberately wrong variant of `spec_22b`: the condition that M says yes on every computable behaviour is dropped.
The variant is false (`Negative.n22_spec_22b`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_22b :
    ¬ EffectivelyVerifiableInLimit K ∧
      (∀ M : Method, Computable M →
        ∃ s : List Bool, ∀ t : List Bool,
          (∃ u, t = s ++ u) → M t = true) := by
  sorry

/-- The variant is false. -/
theorem Negative.n22_spec_22b : ¬ type_of% @spec_22b := by
  intro h
  obtain ⟨s, hs⟩ := h.2 (fun _ => false) (Computable.const _)
  exact Bool.false_ne_true (hs s ⟨[], by simp⟩)

#print axioms Negative.n22_spec_22b
