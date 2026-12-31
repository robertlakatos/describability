import NonVacuity4

/-! Deliberately wrong variant of `spec_20e`: the upper limit instead of the lower one is effectively verifiable in the limit.
The variant is false (`Negative4.n17_spec_20e`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20e {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    EffectivelyVerifiableInLimit
      {w : Behaviour | UpperRateHypothesis w c} ∧
    ((∃ t q, G t q = true) → (∃ t q, G t q = false) →
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | LowerRateHypothesis w c}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | LowerRateHypothesis w c}) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | LowerRateHypothesis w c}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | UpperRateHypothesis w c})) := by
  sorry

/-- The variant is false. -/
theorem Negative4.n17_spec_20e : ¬ type_of% @spec_20e := by
  intro h
  obtain ⟨M, -, hM⟩ := (h chshGame 0 le_rfl zero_lt_one).1
  exact Bridge4.upperRate_not_verifiable (c := 0) (by simp) (by simp) ⟨M, hM⟩

#print axioms Negative4.n17_spec_20e
