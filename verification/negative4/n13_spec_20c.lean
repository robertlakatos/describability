import NonVacuity4

/-! Deliberately wrong variant of `spec_20c`: the questions have the distribution ν in every round, but need not be independent.
The variant is false (`Negative4.n13_spec_20c`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_20c {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] [MeasurableSpace Question]
    [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hprob : IsProbabilityMeasure μ) (hν : IsQuestionDistribution ν)
    (hround : ∀ n q, MeasurableSet {z : ℕ → Question | z n = q} ∧
      μ {z : ℕ → Question | z n = q} = ENNReal.ofReal (ν q)) :
    μ {z : ℕ → Question | NuStochastic z ν} = 1 := by
  sorry

/-- The variant is false. -/
theorem Negative4.n13_spec_20c : ¬ type_of% @spec_20c := by
  intro h
  -- one toss of a fair coin decides all the questions at once
  let : MeasurableSpace (ℕ → Bool) := ⊤
  have hd : ∀ (b : Bool) (S : Set (ℕ → Bool)), Measure.dirac (fun _ : ℕ => b) S =
      S.indicator 1 fun _ : ℕ => b := fun b S =>
    Measure.dirac_apply' _ MeasurableSpace.measurableSet_top
  let μ : Measure (ℕ → Bool) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ => true) + (2⁻¹ : ℝ≥0∞) • Measure.dirac fun _ => false
  have hν : IsQuestionDistribution fun _ : Bool => (1 / 2 : ℝ) :=
    ⟨fun _ => by norm_num, by norm_num⟩
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hμ : ∀ S, μ S = 2⁻¹ * S.indicator 1 (fun _ => true) + 2⁻¹ * S.indicator 1 fun _ => false :=
    fun S => by simp only [μ, add_apply, smul_apply, hd, smul_eq_mul]
  have h1 := h μ (fun _ => 1 / 2)
    ⟨by rw [hμ]; simp [ENNReal.inv_two_add_inv_two]⟩ hν fun n q => ⟨trivial, by
      rw [hμ, h2]; cases q <;> simp [Set.indicator]⟩
  have hn : ∀ b : Bool, (fun _ : ℕ => b) ∉ {z : ℕ → Bool | NuStochastic z fun _ => (1 / 2 : ℝ)} :=
    fun b => not_nuStochastic hν (fun _ => by norm_num) (Computable.const b)
  rw [hμ, Set.indicator_of_notMem (hn _), Set.indicator_of_notMem (hn _)] at h1
  simp at h1

#print axioms Negative4.n13_spec_20c
