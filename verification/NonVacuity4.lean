import Bridge4Rates
import NegativeLemmas

/-!
# The definitions and hypotheses of `Challenge4.lean` say something

`Challenge4.lean` introduces no structure. For the hypotheses of its statements there is an instance
here that satisfies them together, and for every definition an example that has the property and one
that does not. The file uses the bridges, because unguessable and stochastic inputs have to be
constructed. The lemmas at the end are used by the wrong variants in `negative4/`.
-/

open MeasureTheory Filter
open scoped ENNReal
open Describability

namespace NonVacuity4

/-! ### Games and devices -/

/-- The devices see the earlier pairs; the same devices win on one input and not on another. -/
theorem separatedDevices_examples :
    ghzAllPastQuestions (fun n => (n == 0, true)) 2 = [(true, true), (false, true)] ∧
    GHZSeparatedWinsEveryRound (fun _ _ _ => false) (fun _ => (false, false)) ∧
    ¬ GHZSeparatedWinsEveryRound (fun _ _ _ => false) (fun _ => (true, true)) :=
  ⟨by decide, fun _ => rfl, fun h => absurd (h 0) (by decide)⟩

#print axioms NonVacuity4.separatedDevices_examples

/-- Two devices that always answer “no” and a third that knows the whole input win every round. -/
theorem separated_wins (z : ℕ → Bool × Bool) :
    GHZSeparatedWinsEveryRound ![fun _ _ => false, fun _ _ => false,
      fun l _ => (z l.length).1 || (z l.length).2] z := fun n => by
  simp [ghzAllPastQuestions, boolXor]

#print axioms NonVacuity4.separated_wins

/-- The hypotheses of `spec_19a_devices` can be satisfied together. -/
theorem hyp_spec_19a_devices : ∃ (z : ℕ → Bool × Bool) (D : GHZSeparatedDevices),
    Unguessable z ∧ GHZSeparatedWinsEveryRound D z := by
  obtain ⟨z, hz⟩ := Negative.exists_unguessable
  exact ⟨z, _, hz, separated_wins z⟩

#print axioms NonVacuity4.hyp_spec_19a_devices

/-- In CHSH every table loses somewhere, and may lose on a single question of our choice. -/
theorem chsh_conditions : (∀ t, ∃ q, chshGame t q = false) ∧
    ∀ q, ∃ t, ∀ q', q' ≠ q → chshGame t q' = true := by
  constructor <;> decide

#print axioms NonVacuity4.chsh_conditions

/-- In CHSH every question has a winning table; in a game that is always lost none has. -/
theorem winningTable_examples : EveryQuestionHasWinningTable chshGame ∧
    ¬ EveryQuestionHasWinningTable (fun (_ : AnswerTable 2 Bool Bool) (_ : Bool) => false) := by
  refine ⟨?_, fun h => ?_⟩
  · unfold EveryQuestionHasWinningTable; decide
  · obtain ⟨_, h⟩ := h true
    exact Bool.noConfusion h

#print axioms NonVacuity4.winningTable_examples

/-- A full-question model that wins every round of CHSH on every input, and one that does not. -/
theorem fullQuestion_examples :
    (∃ N : FullQuestionModel 2 Bool Bool (Bool × Bool), ∀ z, FullQuestionWinsEveryRound chshGame z N) ∧
    ¬ FullQuestionWinsEveryRound chshGame (fun _ => (true, true)) fun _ _ _ => false := by
  refine ⟨?_, fun h => absurd (h 0) (by decide)⟩
  choose N hN using winningTable_examples.1
  exact ⟨N, fun z n => hN (z n)⟩

#print axioms NonVacuity4.fullQuestion_examples

/-! ### Methods for question sequences -/

/-- “Every question is `true`” is refutable with certainty and verifiable in the limit, both
effectively, and not verifiable with certainty. -/
theorem questionMethod_examples :
    EffectivelyQuestionRefutableWithCertainty {z : ℕ → Bool | ∀ n, z n = true} ∧
    EffectivelyQuestionVerifiableInLimit {z : ℕ → Bool | ∀ n, z n = true} ∧
    ¬ ∃ M : QuestionMethod Bool, QuestionVerifiesWithCertainty M {z : ℕ → Bool | ∀ n, z n = true} := by
  refine ⟨?_, ?_, Bridge4.allWins_not_certain⟩
  · obtain ⟨M, hM, h⟩ := Bell.wins_refutable (w := fun b : Bool => b) Computable.id
    exact ⟨M, hM, fun z => (h z).trans (by simp only [Bridge4.questionSeqPrefix_eq])⟩
  · obtain ⟨M, hM, h⟩ := Bell.wins_effLimitVerifiable (w := fun b : Bool => b) Computable.id
    refine ⟨M, hM, fun z => ?_⟩
    simp only [QuestionEventuallyYes, Bridge4.questionSeqPrefix_eq]
    exact h z

#print axioms NonVacuity4.questionMethod_examples

/-- With one question every input is unguessable and computable. -/
theorem unit_unguessable (z : ℕ → Unit) : Unguessable z ∧ Computable z :=
  ⟨fun _ _ => ⟨0, rfl⟩, Computable.const ()⟩

#print axioms NonVacuity4.unit_unguessable

/-! ### Distributions, the classical value and rates -/

/-- The uniform distribution on the four pairs of questions. -/
noncomputable def unif : Bool × Bool → ℝ := fun _ => 1 / Fintype.card (Bool × Bool)

/-- It is a distribution. -/
theorem unif_distribution : IsQuestionDistribution unif :=
  ⟨fun _ => by unfold unif; positivity, by simp [unif]⟩

#print axioms NonVacuity4.unif_distribution

/-- A distribution on the four pairs that is not uniform. -/
noncomputable def skew : Bool × Bool → ℝ := fun q => if q = (true, true) then 1 / 2 else 1 / 6

/-- It is a distribution, it is not uniform, and no question has probability one. -/
theorem skew_distribution : IsQuestionDistribution skew ∧ (∀ q, skew q < 1) ∧
    ¬ ∀ q, skew q = 1 / Fintype.card (Bool × Bool) := by
  refine ⟨⟨fun q => ?_, ?_⟩, fun q => ?_, fun h => ?_⟩
  · unfold skew; split_ifs <;> norm_num
  · simp [skew, Fintype.sum_prod_type]; norm_num
  · unfold skew; split_ifs <;> norm_num
  · have := h (true, true)
    norm_num [skew] at this

#print axioms NonVacuity4.skew_distribution

/-- Weights that are all zero are not a distribution. -/
theorem not_distribution : ¬ IsQuestionDistribution fun _ : Bool × Bool => (0 : ℝ) := fun h => by
  simpa using h.2

#print axioms NonVacuity4.not_distribution

/-- The classical value of CHSH with uniform questions is 3/4. -/
theorem classicalValue_chsh : ClassicalValue chshGame unif = 3 / 4 := by
  rw [Bridge4.classicalValue_eq, Bell.value_critical (G := Bridge.toGame chshGame)
    chsh_conditions.1 chsh_conditions.2 unif_distribution.1 unif_distribution.2
    (q₀ := (true, true)) fun _ => le_rfl]
  norm_num [unif]

#print axioms NonVacuity4.classicalValue_chsh

/-- If every round is won, both limits of the rate are 1; if every round is lost, both are 0. -/
theorem rate_examples :
    ObservedUpperWinningRate (fun _ => true) = 1 ∧ ObservedLowerWinningRate (fun _ => true) = 1 ∧
    ObservedUpperWinningRate (fun _ => false) = 0 ∧ ObservedLowerWinningRate (fun _ => false) = 0 := by
  have h1 : Tendsto (Bell.rate (fun b : Bool => b) fun _ => true) atTop (nhds 1) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun n hn => by
      have : (n : ℝ) ≠ 0 := by positivity
      simp [Bell.rate, Bell.hits, this]
  have h0 : Tendsto (Bell.rate (fun b : Bool => b) fun _ => false) atTop (nhds 0) :=
    tendsto_const_nhds.congr fun n => by simp [Bell.rate, Bell.hits]
  simp only [Bridge4.observedUpper_eq, Bridge4.observedLower_eq]
  exact ⟨h1.limsup_eq, h1.liminf_eq, h0.limsup_eq, h0.liminf_eq⟩

#print axioms NonVacuity4.rate_examples

/-- The rate after three rounds of which two are won. -/
theorem observedRate_example : ObservedWinningRate (fun n => n != 1) 3 = 2 / 3 := by
  have : (Finset.filter (fun k : ℕ => (k != 1) = true) (Finset.range 3)).card = 2 := by decide
  rw [ObservedWinningRate, ite_eq_right (by norm_num), this]; norm_num

#print axioms NonVacuity4.observedRate_example

/-- “The limit is greater than 1/2” holds if every round is won and not if every round is lost. -/
theorem rateHypothesis_examples :
    LowerRateHypothesis (fun _ => true) (1 / 2) ∧ ¬ LowerRateHypothesis (fun _ => false) (1 / 2) ∧
    UpperRateHypothesis (fun _ => true) (1 / 2) ∧ ¬ UpperRateHypothesis (fun _ => false) (1 / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := rate_examples
  simp only [LowerRateHypothesis, UpperRateHypothesis, h1, h2, h3, h4]
  norm_num

#print axioms NonVacuity4.rateHypothesis_examples

/-- A local model that wins every round has upper winning rate 1. -/
theorem upper_of_wins {d : ℕ} {Q A Question : Type} {G : Game d Q A Question} {z : ℕ → Question}
    {M : LocalModel d Q A Question} (h : WinsEveryRound G z M) : UpperWinningRate G z M = 1 := by
  rw [UpperWinningRate, show ModelWinningBehaviour G z M = fun _ => true from funext h]
  exact rate_examples.1

#print axioms NonVacuity4.upper_of_wins

/-! ### Stochastic inputs -/

/-- Expected and actual hits: the rule that always names {(true, true)}, on a constant input. -/
theorem hits_example :
    ExpectedHits unif (fun _ q => q == (true, true)) (fun _ => (true, true)) 4 = 1 ∧
    ActualHits (fun _ q => q == (true, true)) (fun _ => (true, true)) 4 = 4 := by
  constructor
  · simp [ExpectedHits, unif]
  · simp [ActualHits]

#print axioms NonVacuity4.hits_example

/-- Every distribution has a stochastic input. -/
theorem exists_nuStochastic {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] {ν : Question → ℝ} (hν : IsQuestionDistribution ν) :
    ∃ z, NuStochastic z ν := by
  obtain ⟨z, hz⟩ := Bell.exists_stochastic hν.1 hν.2
  exact ⟨z, (Bridge4.nuStochastic_iff z ν).2 hz⟩

#print axioms NonVacuity4.exists_nuStochastic

/-- A computable input is not stochastic if no question has probability one. -/
theorem not_nuStochastic {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] {ν : Question → ℝ} (hν : IsQuestionDistribution ν) (h1 : ∀ q, ν q < 1)
    {z : ℕ → Question} (hz : Computable z) : ¬ NuStochastic z ν := fun h =>
  Bell.stochastic_not_computable hν.2 h1 ((Bridge4.nuStochastic_iff z ν).1 h) hz

#print axioms NonVacuity4.not_nuStochastic

/-- For uniform questions no pair has probability one. -/
theorem unif_lt_one (q : Bool × Bool) : unif q < 1 := by norm_num [unif]

#print axioms NonVacuity4.unif_lt_one

/-- The hypotheses of `spec_20a` can be satisfied together: on a stochastic input some local model
(it is not computable) wins every round of CHSH. -/
theorem hyp_spec_20a : ∃ (z : ℕ → Bool × Bool) (M : LocalModel 2 Bool Bool (Bool × Bool)),
    NuStochastic z unif ∧ ClassicalValue chshGame unif < UpperWinningRate chshGame z M := by
  obtain ⟨z, hz⟩ := exists_nuStochastic unif_distribution
  obtain ⟨M, hM⟩ := Bell.local_nonmachine_wins (G := Bridge.toGame chshGame) chsh_conditions.2
    ⟨(true, true), (false, false), by decide⟩ z
  refine ⟨z, M, hz, ?_⟩
  rw [classicalValue_chsh, upper_of_wins ((Bridge.spec_winsEveryRound_iff _ _ _).2 hM)]
  norm_num

#print axioms NonVacuity4.hyp_spec_20a

/-! ### Random questions -/

/-- Every distribution is the distribution of some independent questions. -/
theorem exists_iidLaw {Question : Type} [Fintype Question] [DecidableEq Question]
    {ν : Question → ℝ} (hν : IsQuestionDistribution ν) :
    ∃ (_ : MeasurableSpace Question) (_ : MeasurableSpace (ℕ → Question))
      (μ : Measure (ℕ → Question)), IsIIDQuestionLaw μ ν := by
  let : MeasurableSpace Question := ⊤
  have : MeasurableSingletonClass Question := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, hw⟩ := Bell.exists_measure hν.1 hν.2
  refine ⟨inferInstance, inferInstance, Bell.drawn ρ, inferInstance, hν, fun n t => ?_⟩
  have hs : {z : ℕ → Question | questionSeqPrefix z n = List.ofFn t} = Bridge4.seg t := by
    ext z; simp only [Bridge4.questionSeqPrefix_eq]; rfl
  rw [hs, Bridge4.drawn_seg]
  refine ⟨?_, Finset.prod_congr rfl fun i _ => by rw [← hw, Bell.wt, ofReal_measureReal]⟩
  rw [Bridge4.generateFrom_seg]
  exact MeasurableSpace.measurableSet_generateFrom ⟨n, t, rfl⟩

#print axioms NonVacuity4.exists_iidLaw

/-- The zero measure is not such a law. -/
theorem not_iidLaw :
    ¬ IsIIDQuestionLaw (0 : Measure (ℕ → Bool × Bool)) unif := fun h => by
  simpa using h.1.measure_univ

#print axioms NonVacuity4.not_iidLaw

/-- The law of the constant input `true` is the law of independent questions that are `true` with
probability one. -/
theorem iidLaw_dirac : @IsIIDQuestionLaw Bool _ _ ⊤ ⊤ (@Measure.dirac _ ⊤ fun _ => true)
    fun q => if q = true then 1 else 0 := by
  let : MeasurableSpace (ℕ → Bool) := ⊤
  refine ⟨Measure.dirac.isProbabilityMeasure, ⟨fun q => by cases q <;> simp, by simp⟩,
    fun n t => ⟨trivial, ?_⟩⟩
  have hd : ∀ S : Set (ℕ → Bool), Measure.dirac (fun _ : ℕ => true) S =
      S.indicator 1 fun _ : ℕ => true := fun S =>
    Measure.dirac_apply' _ MeasurableSpace.measurableSet_top
  rw [hd]
  have hm : (fun _ : ℕ => true) ∈ {z : ℕ → Bool | questionSeqPrefix z n = List.ofFn t} ↔
      ∀ i, t i = true := by
    rw [Set.mem_ofPred_eq, Bridge4.questionSeqPrefix_eq, prefN, List.ofFn_inj, funext_iff]
    exact forall_congr' fun i => eq_comm
  by_cases h : ∀ i, t i = true
  · rw [Set.indicator_of_mem (hm.2 h)]
    simp [h]
  · rw [Set.indicator_of_notMem (mt hm.1 h)]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

#print axioms NonVacuity4.iidLaw_dirac

end NonVacuity4
