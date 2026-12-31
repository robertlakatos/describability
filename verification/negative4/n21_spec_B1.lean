import NonVacuity4

/-! Deliberately wrong variant of `spec_B1`: “every round is won” is verifiable instead of refutable with certainty.
The variant is false (`Negative4.n21_spec_B1`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_B1 {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ((∃ t q, G t q = true) → (∃ t q, G t q = false) →
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | ∀ n, w n = true}) ∧
      (∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | ∃ n, w n = false}ᶜ) ∧
      (∃ V : Method, VerifiesInLimit V
        {w : Behaviour | ∀ n, w n = true}) ∧
      EffectivelyVerifiableInLimit
        {w : Behaviour | LowerRateHypothesis w c} ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | LowerRateHypothesis w c}) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | LowerRateHypothesis w c}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | UpperRateHypothesis w c}) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | UpperRateHypothesis w c}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | UpperRateHypothesis w c})) ∧
    (2 ≤ Fintype.card Question →
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesWithCertainty V {z : ℕ → Question | Unguessable z}) ∧
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesWithCertainty V {z : ℕ → Question | Unguessable z}ᶜ) ∧
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesInLimit V {z : ℕ → Question | Unguessable z})) ∧
    (∀ ν : Question → ℝ, IsQuestionDistribution ν → (∀ q, ν q < 1) →
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesWithCertainty V {z : ℕ → Question | NuStochastic z ν}) ∧
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesWithCertainty V {z : ℕ → Question | NuStochastic z ν}ᶜ) ∧
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesInLimit V {z : ℕ → Question | NuStochastic z ν})) := by
  sorry

/-- The variant is false. -/
theorem Negative4.n21_spec_B1 : ¬ type_of% @spec_B1 := by
  intro h
  obtain ⟨V, hV⟩ := ((h chshGame 0 le_rfl zero_lt_one).1 ⟨fun _ _ => false, (false, false), by decide⟩
    ⟨fun _ _ => false, (true, true), by decide⟩).2.1
  refine Bridge4.allWins_not_certain ⟨V, fun w => .trans ?_ (hV w)⟩
  simp

#print axioms Negative4.n21_spec_B1
