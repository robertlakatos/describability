import NonVacuity4

/-! Deliberately wrong variant of `spec_20a`: the condition that the input is stochastic is dropped.
The variant is false (`Negative4.n08_spec_20a`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20a {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (z : ℕ → Question) (M : LocalModel d Q A Question)
    (hwin : ClassicalValue G ν < UpperWinningRate G z M) :
    ¬ Computable M := by
  sorry

/-- The variant is false. -/
theorem Negative4.n08_spec_20a : ¬ type_of% @spec_20a := by
  intro h
  refine h chshGame unif unif_distribution (fun _ => (false, false)) (fun _ _ _ => false) ?_
    (Computable.const _)
  rw [classicalValue_chsh, upper_of_wins fun _ => show chshGame (fun _ _ => false) (false, false) =
    true by decide]
  norm_num

#print axioms Negative4.n08_spec_20a
