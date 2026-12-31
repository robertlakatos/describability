import NonVacuity4

/-! Deliberately wrong variant of `spec_19_random`: questions of probability zero are allowed.
The variant is false (`Negative4.n18_spec_19_random`), and Comparator must reject it. -/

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
    (hIID : IsIIDQuestionLaw μ ν) (hpositive : ∀ q, 0 ≤ ν q)
    (G : Game d Q A Question) (hlose : ∀ t, ∃ q, G t q = false) :
    μ {z : ℕ → Question | Unguessable z} = 1 ∧
    μ {z : ℕ → Question | ∀ M : LocalModel d Q A Question,
      Computable M → ¬ WinsEveryRound G z M} = 1 ∧
    ∀ M : LocalModel d Q A Question,
      μ {z : ℕ → Question | ¬ WinsEveryRound G z M} = 1 := by
  sorry

/-- The variant is false. -/
theorem Negative4.n18_spec_19_random : ¬ type_of% @spec_19_random := by
  intro h
  have h1 := (@h 2 Bool Bool Bool _ _ _ _ _ _ _ _ _ ⊤ ⊤ (@Measure.dirac _ ⊤ fun _ => true)
    (fun q => if q = true then 1 else 0) iidLaw_dirac (fun q => by cases q <;> simp)
    (fun _ _ => false) fun _ => ⟨true, rfl⟩).1
  rw [@Measure.dirac_apply' _ ⊤ _ _ MeasurableSpace.measurableSet_top] at h1
  have hn : (fun _ : ℕ => true) ∉ {z : ℕ → Bool | Unguessable z} := fun hu => by
    obtain ⟨n, hn⟩ := hu (fun _ => false) (Computable.const _)
    exact Bool.noConfusion hn
  rw [Set.indicator_of_notMem hn] at h1
  exact zero_ne_one h1

#print axioms Negative4.n18_spec_19_random
