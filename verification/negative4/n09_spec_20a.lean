import NonVacuity4

/-! Deliberately wrong variant of `spec_20a`: reaching the classical value is enough.
The variant is false (`Negative4.n09_spec_20a`), and Comparator must reject it. -/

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
    (hstoch : NuStochastic z ν)
    (hwin : ClassicalValue G ν ≤ UpperWinningRate G z M) :
    ¬ Computable M := by
  sorry

/-- The variant is false. -/
theorem Negative4.n09_spec_20a : ¬ type_of% @spec_20a := by
  intro h
  obtain ⟨z, hz⟩ := exists_nuStochastic unif_distribution
  -- the game that is always won
  refine h (d := 2) (Q := Bool) (A := Bool) (fun _ _ => true) unif unif_distribution z
    (fun _ _ _ => false) hz ?_ (Computable.const _)
  rw [upper_of_wins fun _ => rfl]
  refine csSup_le ⟨_, fun _ _ => false, rfl⟩ ?_
  rintro _ ⟨_, rfl⟩
  simpa using unif_distribution.2.le

#print axioms Negative4.n09_spec_20a
