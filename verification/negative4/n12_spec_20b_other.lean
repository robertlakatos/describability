import NonVacuity4

/-! Deliberately wrong variant of `spec_20b_other`: the condition that ν is not uniform is dropped.
The variant is false (`Negative4.n12_spec_20b_other`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20b_other {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (hsacrifice : ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true) :
    ∃ z : ℕ → Question,
      ¬ ((∃ M : LocalModel d Q A Question, Computable M ∧
          ClassicalValue G ν < UpperWinningRate G z M) ↔ ¬ NuStochastic z ν) := by
  sorry

/-- The variant is false. -/
theorem Negative4.n12_spec_20b_other : ¬ type_of% @spec_20b_other := by
  intro h
  obtain ⟨z, hz⟩ := h chshGame unif unif_distribution chsh_conditions.1 chsh_conditions.2
  refine hz ?_
  simp only [Bridge4.classicalValue_eq, Bridge4.upperWinningRate_eq, Bridge4.nuStochastic_iff]
  exact Describability.Bell.stat_iff_uniform (G := Bridge.toGame chshGame) chsh_conditions.1
    chsh_conditions.2 z

#print axioms Negative4.n12_spec_20b_other
