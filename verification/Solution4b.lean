import Bridge4bTruth

/-!
# The specified statements about judges with coin tosses and about the machine side, proved

The statements are word for word those of `Challenge4b.lean` (Theorems 21 and 22); its definitions
are copied in `Bridge4b.lean`. The proofs go through the bridges of `Bridge.lean`, `Bridge4bJudges.lean`
and `Bridge4bTruth.lean` to the theorems of the repository. Theorem 21(d) is specified in `Challenge5a.lean`, but for
its last sentence, which is `spec_21d_fails` here.
-/

open MeasureTheory
open scoped ENNReal
open Describability
open Describability.CantorSpace (Cantor coin half surelyVerifiable_iff_isOpen)
open Describability.RandomJudge

/-- “¬K can be verified with reliability p exactly if p≤1/2.” (Theorem 21(b), §B.21) -/
theorem spec_21b (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ J : RandomizedMethod, VerifiesWithReliability μ J Kᶜ p) ↔ p ≤ 1 / 2 := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact (Bridge4b.spec_twoSided_iff Kᶜ p).trans twoSided_notK_iff

#print axioms spec_21b

/-- “For p≤1/2 a single coin toss, without looking at the answers, verifies every
hypothesis with reliability p.” (Theorem 21(b), §B.21) -/
theorem spec_21b_trivial (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (p : ℝ) (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    VerifiesWithReliability μ SingleCoinTossJudge H p := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact ⟨fun ω _ => by rw [Bridge4b.singleCoinToss_prob]; exact hpHalf, fun ω _ => by
    rw [Bridge4b.singleCoinToss_prob]; linarith⟩

#print axioms spec_21b_trivial

/-- “There is a computable judge for which Pω=1 exactly when ω is not computable.”
(Theorem 21(c), §B.21) -/
theorem spec_21c (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∉ K := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact (Bridge4b.spec_effAlmostSure_iff Kᶜ).2 almostSure_notK

#print axioms spec_21c

/-- “A probability-one randomized verifier exists exactly for countable
intersections of limit-verifiable hypotheses.” (Theorem 21(c), §B.21) -/
theorem spec_21c_general (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) :
    HasProbabilityOneRandomizedVerifier μ H ↔
      IsCountableIntersectionOfLimitVerifiable H := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact (Bridge4b.spec_almostSure_iff H).trans
    ((almostSure_iff H).trans (Bridge4b.spec_countableIntersection_iff H).symm)

#print axioms spec_21c_general

/-- “The eventual yes event for natural-number answers is measurable.”
(Appendix A.6; Theorem 21(d), §B.21) -/
theorem natSettledYesEvent_measurable (J : NatRandomizedMethod)
    (y : NatBehaviour) : MeasurableSet (NatSettledYesEvent J y) := by
  have h : NatSettledYesEvent J y =
      ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), {r | J.verdict (natPrefix y n) r = true} := by
    ext r; simp [NatSettledYesEvent]
  rw [h]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => J.verdict_event _ true

#print axioms natSettledYesEvent_measurable

/-- “There is a non-computable χ for which {χ} can be verified with probability
one by a computable randomized judge.” (Theorem 21(d), §B.21) -/
theorem spec_21d_fails (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    ∃ χ : Behaviour, ¬ Computable χ ∧
      ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω = χ := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  obtain ⟨χ, h1, h2⟩ := thm9_fails_almostSure
  exact ⟨χ, h1, (Bridge4b.spec_effAlmostSure_iff {χ}).2 h2⟩

#print axioms spec_21d_fails

/-- “For respondents without memory, every randomized questioning judge has a
passive judge with the same yes-set for every fixed sequence of coin tosses.”
(Theorem 21(e), §B.21) -/
theorem spec_21e (J : RandomizedQuestioningJudge) :
    ∃ P : RandomizedMethod, ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  obtain ⟨M, hM, h⟩ := exists_passive (q := fun r h => J.question h r) (M := fun r h => J.verdict h r)
    (fun t k => J.question_event t k) (fun t => J.verdict_event t true)
  refine ⟨Bridge4b.ofJudge M hM, fun ω r => ?_⟩
  have h1 := Set.ext_iff.1 (h ω) r
  simp only [Settles, IntSettles, Set.mem_ofPred_eq, ge_iff_le] at h1
  simp only [Bridge4b.spec_transcript_eq, Bridge.boolPrefix_eq_prefN]
  exact h1.symm

#print axioms spec_21e

/-- “The hypothesis that the respondent is computable from x is verifiable in the
limit, but not by an x-computable method; neither is its opposite.”
(Proposition 18 and Theorem 22(c), §§B.18, B.22) -/
theorem spec_22c (x : NatBehaviour) :
    (∃ M : Method, VerifiesInLimit M
      {ω : Behaviour | OracleComputableFrom x ω}) ∧
    ¬ RelVerifiesInLimit x {ω : Behaviour | OracleComputableFrom x ω} ∧
    ¬ RelVerifiesInLimit x {ω : Behaviour | ¬ OracleComputableFrom x ω} := by
  have hc : {ω : Behaviour | OracleComputableFrom x ω} = {ω | Oracle.RecFn x ω} :=
    Set.ext fun ω => Bridge4b.spec_oracleComputableFrom_iff x ω
  have hn : {ω : Behaviour | ¬ OracleComputableFrom x ω} = {ω | ¬ Oracle.RecFn x ω} :=
    Set.ext fun ω => not_congr (Bridge4b.spec_oracleComputableFrom_iff x ω)
  rw [hc, hn, Bridge.spec_verifiableInLimit_iff, Bridge4b.spec_relVerifiesInLimit_iff,
    Bridge4b.spec_relVerifiesInLimit_iff]
  exact MachineSide.same_kind x

#print axioms spec_22c

/-- “K is verifiable with reliability p by a computable randomized judge exactly
if p≤1/2; it cannot be verified with probability one, while ¬K can.”
(Theorem 22(e), §B.22) -/
theorem spec_22e (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        VerifiesWithReliability μ J K p) ↔ p ≤ 1 / 2) ∧
    (¬ ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∈ K) ∧
    (∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∉ K) := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact ⟨(Bridge4b.spec_effTwoSided_iff K p).trans MachineSide.effTwoSided_K_iff,
    fun h => MachineSide.K_not_effAlmostSure ((Bridge4b.spec_effAlmostSure_iff K).1 h),
    (Bridge4b.spec_effAlmostSure_iff Kᶜ).2 almostSure_notK⟩

#print axioms spec_22e

/-- “Without witnesses, asserting exactly the true arithmetic sentences is
refutable in the limit effectively, but effectively neither refutable with
certainty nor verifiable in the limit; non-computably it is refutable with
certainty and verifiable in the limit.” (Theorem 22, final paragraph, §B.22) -/
theorem spec_22_truths (E : ArithmeticEnumeration) :
    EffectivelyRefutableInLimit (ExactlyTrueSentencesHypothesis E) ∧
    ¬ EffectivelyRefutableWithCertainty (ExactlyTrueSentencesHypothesis E) ∧
    ¬ EffectivelyVerifiableInLimit (ExactlyTrueSentencesHypothesis E) ∧
    (∃ M : Method, ¬ Computable M ∧
      VerifiesWithCertainty M (ExactlyTrueSentencesHypothesis E)ᶜ) ∧
    (∃ N : Method, ¬ Computable N ∧
      VerifiesInLimit N (ExactlyTrueSentencesHypothesis E)) := by
  refine ⟨(Bridge.spec_effectivelyVerifiableInLimit_iff _).2 (Bridge4b.truth_effLimitRefutable E),
    Bridge4b.truth_not_refutable E, Bridge4b.truth_not_limitVerifiable E, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (Bridge.spec_verifiableWithCertainty_iff _).2
      ((surelyVerifiable_iff_isOpen ({TrueSentenceBehaviour E}ᶜ : Set Cantor)).2 isOpen_compl_singleton)
    exact ⟨M, fun hc => Bridge4b.truth_not_refutable E ⟨M, hc, hM⟩, hM⟩
  · obtain ⟨N, hN⟩ := (Bridge.spec_verifiableInLimit_iff _).2
      (MachineSide.limitVerifiable_of_countable (Set.countable_singleton (TrueSentenceBehaviour E)))
    exact ⟨N, fun hc => Bridge4b.truth_not_limitVerifiable E ⟨N, hc, hN⟩, hN⟩

#print axioms spec_22_truths
