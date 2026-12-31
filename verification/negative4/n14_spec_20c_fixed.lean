import NonVacuity4

/-! Deliberately wrong variant of `spec_20c_fixed`: the local model may be chosen after the input.
The variant is false (`Negative4.n14_spec_20c_fixed`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20c_fixed {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    [MeasurableSpace Question] [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν)
    (G : Game d Q A Question)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) (n : ℕ) :
    μ {z : ℕ → Question |
      ∃ M : LocalModel d Q A Question, ClassicalValue G ν + ε ≤ WinningRate G z M n} ≤
        ENNReal.ofReal (Real.exp (-(ε ^ 2 * (n : ℝ)) / 4)) := by
  sorry

/-- The variant is false. -/
theorem Negative4.n14_spec_20c_fixed : ¬ type_of% @spec_20c_fixed := by
  intro h
  obtain ⟨i₁, i₂, μ, hμ⟩ := exists_iidLaw unif_distribution
  have h1 := h μ unif hμ chshGame (1 / 4) (by norm_num) (by norm_num) 1
  have hu : {z : ℕ → Bool × Bool | ∃ M : LocalModel 2 Bool Bool (Bool × Bool),
      ClassicalValue chshGame unif + 1 / 4 ≤ WinningRate chshGame z M 1} = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨t, ht⟩ := winningTable_examples.1 (z 0)
    refine ⟨fun _ => t, ?_⟩
    have h1 : WinningRate chshGame z (fun _ => t) 1 = 1 := by
      rw [Bridge4.winningRate_eq, Describability.Bell.winRate, Describability.Bell.hits]
      simp [Bridge.toGame, ht]
    rw [classicalValue_chsh, h1]
    norm_num
  have := hμ.1
  rw [hu, measure_univ, ENNReal.one_le_ofReal, Real.one_le_exp_iff] at h1
  norm_num at h1

#print axioms Negative4.n14_spec_20c_fixed
