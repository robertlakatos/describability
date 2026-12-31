import NonVacuity4

/-! Deliberately wrong variant of `spec_20e`: c = 1 is allowed.
The variant is false (`Negative4.n16_spec_20e`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20e {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    EffectivelyVerifiableInLimit
      {w : Behaviour | LowerRateHypothesis w c} ∧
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
theorem Negative4.n16_spec_20e : ¬ type_of% @spec_20e := by
  intro h
  refine ((h chshGame 1 zero_le_one le_rfl).2 ⟨fun _ _ => false, (false, false), by decide⟩
    ⟨fun _ _ => false, (true, true), by decide⟩).1 ⟨fun _ => true, fun w => ?_⟩
  refine ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun _ hw => ?_⟩
  have hw' : ((1 : ℚ) : ℝ) < ObservedLowerWinningRate w := hw
  rw [Bridge4.observedLower_eq, Describability.Bell.lt_liminf_rate
    (u := Describability.Bell.rate (fun b : Bool => b) w) (fun n => (Describability.Bell.rate_mem (fun _ b => b) w n).1)
    (fun n => (Describability.Bell.rate_mem (fun _ b => b) w n).2)] at hw'
  obtain ⟨ε, hε, he⟩ := hw'
  obtain ⟨n, hn⟩ := he.exists
  have := (Describability.Bell.rate_mem (fun _ b => b) w n).2
  have hn' : ((1 : ℚ) : ℝ) + ε ≤ Describability.Bell.hits (fun _ b => b) w n / n := hn
  push_cast at hn'
  linarith

#print axioms Negative4.n16_spec_20e
