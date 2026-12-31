import NonVacuity4

/-! Deliberately wrong variant of `spec_20b`: the condition that ν is uniform is dropped.
The variant is false (`Negative4.n10_spec_20b`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (hsacrifice : ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧
      ClassicalValue G ν < UpperWinningRate G z M) ↔ ¬ NuStochastic z ν := by
  sorry

/-- The variant is false. -/
theorem Negative4.n10_spec_20b : ¬ type_of% @spec_20b := by
  intro h
  have hs := skew_distribution
  refine hs.2.2 fun q => congrFun ((Describability.Bell.stat_iff_only_uniform
    (G := Bridge.toGame chshGame) chsh_conditions.1 chsh_conditions.2 hs.1.1 hs.1.2).1 fun z => ?_) q
  simpa only [Bridge4.classicalValue_eq, Bridge4.upperWinningRate_eq, Bridge4.nuStochastic_iff] using
    h chshGame skew hs.1 chsh_conditions.1 chsh_conditions.2 z

#print axioms Negative4.n10_spec_20b
