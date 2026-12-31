import NonVacuity2b

/-! Deliberately wrong variant of `spec_4c`: “not verifiable with certainty” is replaced by “not verifiable in the limit”.
The variant is false (`Negative2b.n07_spec_4c`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_4c (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → Bool) (hf : ¬ Computable f) :
    (¬ ∃ M : Method, VerifiesInLimit M (KK f)) ∧
    (∀ Φ : RandomBinaryMachine,
      μ {r | RandomMachineRealizesAbility Φ f r} = 0) := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n07_spec_4c : ¬ type_of% @spec_4c := by
  intro h
  obtain ⟨f, hf⟩ := NonVacuity2b.exists_not_computable
  refine (h (coin half) Negative.fair f hf).1 ⟨NonVacuity2b.pathTree f, fun ω => ?_⟩
  have hb := (NonVacuity2b.pathTree_spec f).2.1
  constructor
  · intro hω
    obtain rfl : ω = f := funext hω
    exact ⟨0, fun n _ => hb n⟩
  · rintro ⟨N, hN⟩ i
    have h := hN (N + i + 1) (by omega)
    rw [NonVacuity2b.pathTree, decide_eq_true_iff] at h
    simp only [boolPrefix, List.length_map, List.length_range] at h
    exact List.map_inj_left.1 h i (List.mem_range.2 (by omega))

#print axioms Negative2b.n07_spec_4c
