import NegativeLemmas

/-! Deliberately wrong variant of `spec_22b`: the condition that M is computable is dropped in the second half.
The variant is false (`Negative.n21_spec_22b`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_22b :
    ¬ EffectivelyVerifiableInLimit K ∧
      (∀ M : Method, (∀ ω, Computable ω → EventuallySaysYes M ω) →
        ∃ s : List Bool, ∀ t : List Bool,
          (∃ u, t = s ++ u) → M t = true) := by
  sorry

/-- The variant is false. -/
theorem Negative.n21_spec_22b : ¬ type_of% @spec_22b := by
  intro h
  obtain ⟨M, hM⟩ := Negative.exists_method_K
  obtain ⟨s, hs⟩ := h.2 M fun ω hω => (hM ω).1 hω
  obtain ⟨ω, hω, hext⟩ := Negative.exists_not_computable_ext s
  exact hω ((hM ω).2 ⟨s.length, fun n hn => hs _ (hext n hn)⟩)

#print axioms Negative.n21_spec_22b
