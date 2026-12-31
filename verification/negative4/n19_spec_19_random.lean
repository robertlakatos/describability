import NonVacuity4

/-! Deliberately wrong variant of `spec_19_random`: the condition that every table loses somewhere is dropped.
The variant is false (`Negative4.n19_spec_19_random`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19_random {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    [MeasurableSpace Question] [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν) (hpositive : ∀ q, 0 < ν q)
    (G : Game d Q A Question) :
    μ {z : ℕ → Question | Unguessable z} = 1 ∧
    μ {z : ℕ → Question | ∀ M : LocalModel d Q A Question,
      Computable M → ¬ WinsEveryRound G z M} = 1 ∧
    ∀ M : LocalModel d Q A Question,
      μ {z : ℕ → Question | ¬ WinsEveryRound G z M} = 1 := by
  sorry

/-- The variant is false. -/
theorem Negative4.n19_spec_19_random : ¬ type_of% @spec_19_random := by
  intro h
  obtain ⟨i₁, i₂, μ, hμ⟩ := exists_iidLaw unif_distribution
  have h1 := (h μ unif hμ (fun _ => by norm_num [unif]) (d := 2) (Q := Bool) (A := Bool)
    fun _ _ => true).2.2 fun _ _ _ => false
  simp [WinsEveryRound] at h1

#print axioms Negative4.n19_spec_19_random
