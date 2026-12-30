import NegativeLemmas

/-! Deliberately wrong variant of `spec_14`: the condition that H is effectively refutable is dropped.
The variant is false (`Negative.n07_spec_14`), and Comparator must reject it. -/

open MeasureTheory

/-- Wrong on purpose. -/
theorem spec_14 (f : ℕ → ℕ) :
    (∃ (Φ : TuringFunctional) (H : Set NatBehaviour), IsWitnessFormat f Φ H) ↔ Hyperarithmetical f := by
  sorry

/-- The variant is false. -/
theorem Negative.n07_spec_14 : ¬ type_of% @spec_14 := by
  intro h
  obtain ⟨f, hf⟩ := Negative.exists_not_hyp
  -- f itself is the only witness, and the functional reads it off
  refine hf ((h f).1 ⟨⟨fun p => p.1[p.2]?, Primrec.list_getElem?.to_comp, ?_⟩, {f}, ⟨f, rfl⟩, ?_⟩)
  · rintro s t n a ⟨u, rfl⟩ hs
    obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hs
    simpa [List.getElem?_append_left hn] using hs
  · rintro y rfl n
    exact ⟨n + 1, by simp [natPrefix]⟩

#print axioms Negative.n07_spec_14
