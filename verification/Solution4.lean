import Bridge4Rates

/-!
# The statements of the fourth file of part two, proved

The statements are word for word those of `Challenge4.lean`; its definitions are copied in
`Bridge4.lean`. The proofs go through the bridges of `Bridge4Games.lean` (games, methods, rates),
`Bridge4Random.lean` (the law of the questions) and `Bridge4Rates.lean` (rates as hypotheses) to the
theorems of the repository. Only Theorem 19(c) is proved here directly.
-/

open MeasureTheory
open scoped ENNReal
open Describability

/-- “In the GHZ game, three separate devices winning every round on an
unguessable input cannot all be machines.” (Theorem 19(a), §B.19) -/
theorem spec_19a_devices (z : ℕ → Bool × Bool) (D : GHZSeparatedDevices)
    (hunguessable : Unguessable z) (hwins : GHZSeparatedWinsEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  intro h
  have key : ∀ {D : GHZSeparatedDevice}, Computable D → Computable₂ D :=
    fun h => (Bridge4.computable_curry_iff _).1 h
  refine Bell.ghz_certifies ((Bridge.spec_unguessable_iff z).1 hunguessable)
    (A := D 0) (B := D 1) (C := D 2) (fun n => ?_) ⟨key (h 0), key (h 1), key (h 2)⟩
  simpa only [ghzAllPastQuestions, Bridge.map_range_eq, Bridge.spec_boolXor_eq] using hwins n

#print axioms spec_19a_devices

/-- “Every question has a winning table exactly when every input admits a local
model that wins every round.” (Theorem 19(c), §B.19) -/
theorem spec_19c {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) :
    EveryQuestionHasWinningTable G ↔
      ∀ z : ℕ → Question, ∃ M : LocalModel d Q A Question,
        WinsEveryRound G z M := by
  constructor
  · intro h z
    choose t ht using h
    exact ⟨fun l => t (z l.length), fun n => by simp [questionHistory, ht]⟩
  · intro h q
    obtain ⟨M, hM⟩ := h fun _ => q
    exact ⟨_, hM 0⟩

#print axioms spec_19c

/-- “The condition that every question has a winning table is necessary.”
(Theorem 19(c), §B.19) -/
theorem spec_19c_necessary {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question)
    (h : ∀ z : ℕ → Question, ∃ M : LocalModel d Q A Question,
      WinsEveryRound G z M) :
    EveryQuestionHasWinningTable G := by
  intro q
  obtain ⟨M, hM⟩ := h fun _ => q
  exact ⟨_, hM 0⟩

#print axioms spec_19c_necessary

/-- “If every question has a winning table, a computable non-local model that sees
the full question always wins.” (Theorem 19(c), §B.19) -/
theorem spec_19c_nonlocal {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (h : EveryQuestionHasWinningTable G) :
    ∃ N : FullQuestionModel d Q A Question, Computable N ∧
      ∀ z : ℕ → Question, FullQuestionWinsEveryRound G z N := by
  choose t ht using h
  exact ⟨t, (Primrec.dom_finite t).to_comp, fun z n => ht (z n)⟩

#print axioms spec_19c_nonlocal

/-- “If there are at least two questions, an unguessable input is non-computable,
and unguessability cannot be verified in the limit.” (Theorem 19(d), §B.19) -/
theorem spec_19d {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (hcard : 2 ≤ Fintype.card Question)
    (z : ℕ → Question) (hu : Unguessable z) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | Unguessable w} := by
  have hQ : ∃ a b : Question, a ≠ b := by
    have := Fintype.one_lt_card_iff_nontrivial.1 (show 1 < Fintype.card Question by omega)
    exact exists_pair_ne Question
  refine ⟨Bell.unguessable_not_computable hQ ((Bridge.spec_unguessable_iff z).1 hu), ?_⟩
  rw [Bridge4.verifiableInLimit_iff]
  simp only [Bridge.spec_unguessable_iff]
  exact Bell.unguessable_not_limitVerifiable hQ

#print axioms spec_19d

/-- “The hypothesis that the devices win every round is effectively refutable
with certainty.” (Theorem 19(e), §B.19) -/
theorem spec_19e :
    EffectivelyRefutableWithCertainty {w : Behaviour | ∀ n, w n = true} := by
  obtain ⟨M, hM, h⟩ := Bell.wins_refutable (w := fun b : Bool => b) Computable.id
  refine ⟨M, hM, fun ω => ?_⟩
  simp only [Bridge.boolPrefix_eq_prefN]
  exact h ω

#print axioms spec_19e

/-- “If z is ν-stochastic and the upper limit of a local model’s winning rate
exceeds the classical value, the model is not computable.” (Theorem 20(a), §B.20) -/
theorem spec_20a {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (z : ℕ → Question) (M : LocalModel d Q A Question)
    (hstoch : NuStochastic z ν)
    (hwin : ClassicalValue G ν < UpperWinningRate G z M) :
    ¬ Computable M := by
  rw [Bridge4.classicalValue_eq, Bridge4.upperWinningRate_eq] at hwin
  exact Bell.certify_stat hν.2 ((Bridge4.nuStochastic_iff z ν).1 hstoch) hwin

#print axioms spec_20a

/-- “For uniform ν, some computable local model exceeds the classical value on z
exactly if z is not ν-stochastic.” (Theorem 20(b), §B.20) -/
theorem spec_20b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (huniform : ∀ q, ν q = 1 / Fintype.card Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (hsacrifice : ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧
      ClassicalValue G ν < UpperWinningRate G z M) ↔ ¬ NuStochastic z ν := by
  obtain rfl : ν = fun _ => 1 / (Fintype.card Question : ℝ) := funext huniform
  simp only [Bridge4.classicalValue_eq, Bridge4.upperWinningRate_eq, Bridge4.nuStochastic_iff]
  exact Bell.stat_iff_uniform (G := Bridge.toGame G) heveryTableLoses hsacrifice z

#print axioms spec_20b

/-- “For every non-uniform ν there is an input on which the equivalence in 20(b)
fails.” (Theorem 20(b), §B.20) -/
theorem spec_20b_other {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (hsacrifice : ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (hnonuniform : ¬ ∀ q, ν q = 1 / Fintype.card Question) :
    ∃ z : ℕ → Question,
      ¬ ((∃ M : LocalModel d Q A Question, Computable M ∧
          ClassicalValue G ν < UpperWinningRate G z M) ↔ ¬ NuStochastic z ν) := by
  simp only [Bridge4.classicalValue_eq, Bridge4.upperWinningRate_eq, Bridge4.nuStochastic_iff]
  have h := (Bell.stat_iff_only_uniform (G := Bridge.toGame G) heveryTableLoses hsacrifice
    hν.1 hν.2).not.2 fun h => hnonuniform fun q => congrFun h q
  exact not_forall.1 h

#print axioms spec_20b_other

/-- “If questions are drawn independently according to ν, the input is ν-stochastic
with probability one.” (Theorem 20(c), §B.20) -/
theorem spec_20c {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] [MeasurableSpace Question]
    [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν) :
    μ {z : ℕ → Question | NuStochastic z ν} = 1 := by
  obtain ⟨m, hm, ρ, hρ, rfl, -, h⟩ := Bridge4.iid_law μ ν hIID
  refine h _ ?_
  simp only [Bridge4.nuStochastic_iff]
  exact Bell.stochastic_ae ρ

#print axioms spec_20c

/-- “A local model fixed in advance exceeds the classical value by at least ε
after n rounds with probability at most exp(−ε²n/4).” (Theorem 20(c), §B.20) -/
theorem spec_20c_fixed {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    [MeasurableSpace Question] [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν)
    (G : Game d Q A Question) (M : LocalModel d Q A Question)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) (n : ℕ) :
    μ {z : ℕ → Question |
      ClassicalValue G ν + ε ≤ WinningRate G z M n} ≤
        ENNReal.ofReal (Real.exp (-(ε ^ 2 * (n : ℝ)) / 4)) := by
  have := hIID.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using prob_le_one
  obtain ⟨m, hm, ρ, hρ, rfl, h, -⟩ := Bridge4.iid_law μ ν hIID
  simp only [Bridge4.classicalValue_eq, Bridge4.winningRate_eq]
  rw [h]
  · convert Bell.fixed_model_tail (Bridge.toGame G) ρ M hε0 hε2 hn using 3
    ring
  · exact Bridge4.measurableSet_winRate _ _ _ _

#print axioms spec_20c_fixed

/-- “If no question has probability one, a ν-stochastic input is non-computable,
and no method verifies ν-stochasticity in the limit.” (Theorem 20(d), §B.20) -/
theorem spec_20d {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν) (hnontrivial : ∀ q, ν q < 1)
    (z : ℕ → Question) (hstoch : NuStochastic z ν) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | NuStochastic w ν} := by
  refine ⟨Bell.stochastic_not_computable hν.2 hnontrivial ((Bridge4.nuStochastic_iff z ν).1 hstoch), ?_⟩
  rw [Bridge4.verifiableInLimit_iff]
  simp only [Bridge4.nuStochastic_iff]
  exact Bell.stochastic_not_limitVerifiable hν.1 hν.2 hnontrivial

#print axioms spec_20d

/-- “The lower-limit hypothesis is effectively verifiable in the limit; if rounds
can both be won and lost, it is not refutable in the limit and neither it nor its
complement is verifiable with certainty; the upper-limit formulation is not
verifiable even in the limit.” (Theorem 20(e), §B.20) -/
theorem spec_20e {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    EffectivelyVerifiableInLimit
      {w : Behaviour | LowerRateHypothesis w c} ∧
    ((∃ t q, G t q = true) → (∃ t q, G t q = false) →
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | LowerRateHypothesis w c}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | LowerRateHypothesis w c}) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | LowerRateHypothesis w c}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | UpperRateHypothesis w c})) := by
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  exact ⟨Bridge4.lowerRate_effectivelyVerifiable hc0, fun _ _ =>
    ⟨Bridge4.lowerRate_not_refutable hc0' hc1', (Bridge4.lowerRate_not_certain hc0' hc1').1,
      (Bridge4.lowerRate_not_certain hc0' hc1').2, Bridge4.upperRate_not_verifiable hc0' hc1'⟩⟩

#print axioms spec_20e

/-- “If questions are i.i.d. from a common distribution giving every question
positive probability, the input is unguessable almost surely; no computable local
model wins every round, even if selected after seeing the input; and every fixed
local model loses almost surely.” (Probabilistic version after Theorem 19, §B.19) -/
theorem spec_19_random {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    [MeasurableSpace Question] [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν) (hpositive : ∀ q, 0 < ν q)
    (G : Game d Q A Question) (hlose : ∀ t, ∃ q, G t q = false) :
    μ {z : ℕ → Question | Unguessable z} = 1 ∧
    μ {z : ℕ → Question | ∀ M : LocalModel d Q A Question,
      Computable M → ¬ WinsEveryRound G z M} = 1 ∧
    ∀ M : LocalModel d Q A Question,
      μ {z : ℕ → Question | ¬ WinsEveryRound G z M} = 1 := by
  obtain ⟨m, hm, ρ, hρ, rfl, -, h⟩ := Bridge4.iid_law μ ν hIID
  have hpos : ∀ q, ρ {q} ≠ 0 := fun q h0 => by
    have := hpositive q
    simp [Bell.wt, measureReal_def, h0] at this
  refine ⟨h _ ?_, h _ ?_, fun M => h _ ?_⟩
  · simp only [Bridge.spec_unguessable_iff]
    exact Bell.unguessable_ae ρ hpos
  · filter_upwards [Bell.certifies_ae (G := Bridge.toGame G) hlose ρ hpos] with z hz M hM hw
    exact hz M ((Bridge.spec_winsEveryRound_iff G z M).1 hw) hM
  · simp only [Bridge.spec_winsEveryRound_iff]
    exact Bell.fixed_model_loses_ae (G := Bridge.toGame G) hlose ρ hpos M

#print axioms spec_19_random

/-- “Table B1 gives the testability of winning every round, limiting winning rates,
unguessability and ν-stochasticity.” (Table B1, §B.20; the caption does not restrict
the judge to a machine) -/
theorem spec_B1 {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ((∃ t q, G t q = true) → (∃ t q, G t q = false) →
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | ∀ n, w n = true}) ∧
      (∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | ∃ n, w n = false}) ∧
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
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
  have hup := Bridge4.upperRate_not_verifiable hc0' hc1'
  refine ⟨fun _ _ => ⟨Bridge4.allWins_not_certain, Bridge4.someLoss_certain, Bridge4.allWins_limit,
    Bridge4.lowerRate_effectivelyVerifiable hc0, (Bridge4.lowerRate_not_certain hc0' hc1').1,
    (Bridge4.lowerRate_not_certain hc0' hc1').2, ?_, ?_, hup⟩, fun hcard => ?_, fun ν hν hlt => ?_⟩
  · rw [Bridge4.behaviour_verifiableInLimit_iff] at hup
    rw [Bridge4.behaviour_verifiableWithCertainty_iff]
    exact fun h => hup (Bridge4.limit_of_surely h)
  · rw [Bridge4.behaviour_verifiableInLimit_iff] at hup
    rw [Bridge4.behaviour_verifiableWithCertainty_iff]
    exact fun h => hup (Bridge4.limit_of_surely_compl h)
  · have hQ : ∃ a b : Question, a ≠ b := by
      have := Fintype.one_lt_card_iff_nontrivial.1 (show 1 < Fintype.card Question by omega)
      exact exists_pair_ne Question
    simp only [Bridge.spec_unguessable_iff]
    exact Bridge4.none_of_not_limit (Bell.unguessable_not_limitVerifiable hQ)
  · simp only [Bridge4.nuStochastic_iff]
    exact Bridge4.none_of_not_limit (Bell.stochastic_not_limitVerifiable hν.1 hν.2 hlt)

#print axioms spec_B1
