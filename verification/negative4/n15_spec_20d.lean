import NonVacuity4

/-! Deliberately wrong variant of `spec_20d`: the condition that no question has probability one is dropped.
The variant is false (`Negative4.n15_spec_20d`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20d {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (z : ℕ → Question) (hstoch : NuStochastic z ν) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | NuStochastic w ν} := by
  sorry

/-- The variant is false. -/
theorem Negative4.n15_spec_20d : ¬ type_of% @spec_20d := by
  intro h
  have hν : IsQuestionDistribution fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  obtain ⟨z, hz⟩ := exists_nuStochastic hν
  exact (h _ hν z hz).1 (unit_unguessable z).2

#print axioms Negative4.n15_spec_20d
