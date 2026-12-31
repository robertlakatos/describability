import Challenge
import Challenge2
import Challenge3
import Challenge4

open MeasureTheory
open scoped ENNReal

/-! Independent specification of randomized judges and the machine direction.
    Proofs are intentionally omitted as required by the task. -/

/-- “A judge verifies H with reliability p when Pω ≥ p on H and Pω ≤ 1 − p outside H.” (Appendix A.6; Theorem 21, §B.21) -/
def VerifiesWithReliability (μ : Measure Behaviour) (J : RandomizedMethod)
    (H : Set Behaviour) (p : ℝ) : Prop :=
  (∀ ω, ω ∈ H → p ≤ ProbabilityOfYes μ J ω) ∧
  (∀ ω, ω ∉ H → ProbabilityOfYes μ J ω ≤ 1 - p)
/-- “The property is an intersection of countably many hypotheses verifiable in the limit.” (Theorem 21(c), §B.21) -/
def IsCountableIntersectionOfLimitVerifiable (H : Set Behaviour) : Prop :=
  ∃ Hs : ℕ → Set Behaviour,
    (∀ n, ∃ M : Method, VerifiesInLimit M (Hs n)) ∧
    ∀ ω, ω ∈ H ↔ ∀ n, ω ∈ Hs n
/-- “There is a judge for H with Pω = 1 exactly on H.” (Theorem 21(c), §B.21) -/
def HasProbabilityOneRandomizedVerifier (μ : Measure Behaviour) (H : Set Behaviour) : Prop :=
  ∃ J : RandomizedMethod,
    ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∈ H
/-- “¬K can be verified with reliability p exactly if p ≤ 1/2.” (Theorem 21(b), §B.21) -/
theorem spec_21b (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ J : RandomizedMethod, VerifiesWithReliability μ J Kᶜ p) ↔ p ≤ 1 / 2 := by
  sorry
/-- “For p ≤ 1/2 a single coin toss, without looking at the answers, verifies every hypothesis with reliability p.” (Theorem 21(b), §B.21) -/
theorem spec_21b_trivial (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (p : ℝ) (hp0 : 0 ≤ p) (hpHalf : p ≤ 1 / 2) :
    ∃ J : RandomizedMethod, VerifiesWithReliability μ J H p := by
  sorry
/-- “There is a computable judge for which Pω = 1 exactly when ω is not computable.” (Theorem 21(c), §B.21) -/
theorem spec_21c (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∉ K := by
  sorry
/-- “In general, there is a judge for H with Pω = 1 exactly on H iff H is an intersection of countably many hypotheses verifiable in the limit.” (Theorem 21(c), §B.21) -/
theorem spec_21c_general (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) :
    HasProbabilityOneRandomizedVerifier μ H ↔
      IsCountableIntersectionOfLimitVerifiable H := by
  sorry

/-- “A randomized judge for natural-number answers gives a verdict from the finite answer prefix and fair coin sequence.” (Appendix A.6; Theorem 21(d), §B.21) -/
structure NatRandomizedMethod where
  verdict : List ℕ → Behaviour → Bool
  verdict_event : ∀ s b, MeasurableSet {r : Behaviour | verdict s r = b}
/-- “The probability of settling on yes for a natural-number respondent.” (Appendix A.6; Theorem 21(d), §B.21) -/
def NatSettledYesEvent (J : NatRandomizedMethod) (y : NatBehaviour) : Set Behaviour :=
  {r | ∃ N, ∀ n, N ≤ n → J.verdict (natPrefix y n) r = true}
/-- “The event that a randomized natural-answer judge eventually settles on yes is measurable.” (Appendix A.6; Theorem 21(d), §B.21) -/
theorem natSettledYesEvent_measurable (J : NatRandomizedMethod) (y : NatBehaviour) :
    MeasurableSet (NatSettledYesEvent J y) := by
  sorry
/-- “The probability that the randomized natural-answer judge settles on yes.” (Appendix A.6; Theorem 21(d), §B.21) -/
def NatProbabilityOfYes (μ : Measure Behaviour) (J : NatRandomizedMethod)
    (y : NatBehaviour) : ℝ := (μ (NatSettledYesEvent J y)).toReal
/-- “For a computable randomized judge, each verdict is computable from finite answer and coin prefixes.” (Appendix A.6; Theorem 21(d), §B.21) -/
def ComputableNatRandomizedMethod (J : NatRandomizedMethod) : Prop :=
  ∃ vrun : List ℕ × List Bool → Option Bool,
    Computable vrun ∧
    (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b → vrun (s, v) = some b) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))
/-- “A randomized method verifies H with reliability p.” (Appendix A.6; Theorem 21(d), §B.21) -/
def NatVerifiesWithReliability (μ : Measure Behaviour) (J : NatRandomizedMethod)
    (H : Set NatBehaviour) (p : ℝ) : Prop :=
  (∀ y, y ∈ H → p ≤ NatProbabilityOfYes μ J y) ∧
  (∀ y, y ∉ H → NatProbabilityOfYes μ J y ≤ 1 - p)
/-- “A witness format is verifiable by a computable randomized judge with reliability greater than 1/2.” (Theorem 21(d), §B.21) -/
def HasRandomizedNatLimitWitnessFormat (μ : Measure Behaviour) (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ J : NatRandomizedMethod, ∃ p : ℝ,
      1 / 2 < p ∧ ComputableNatRandomizedMethod J ∧
      NatVerifiesWithReliability μ J H p
/-- “A witness format is refutable by a computable randomized judge with reliability greater than 1/2.” (Theorem 21(d), §B.21) -/
def HasRandomizedNatRefutableWitnessFormat (μ : Measure Behaviour) (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ J : NatRandomizedMethod, ∃ p : ℝ,
      1 / 2 < p ∧ ComputableNatRandomizedMethod J ∧
      NatVerifiesWithReliability μ J Hᶜ p

/-- “Theorem 9, Corollary 10 and Theorem 14 also hold for computable randomized judges with reliability p > 1/2.” (Theorem 21(d), §B.21) -/
theorem spec_21d (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    (∀ H : Set Behaviour, H.Nonempty → ExcludesEveryMachine H →
      ((∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
          ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p) ∨
       EffectivelyRefutableWithCertainty H) →
      Cardinal.continuum ≤ Cardinal.mk H) ∧
    (∀ H : Set Behaviour, H.Nonempty → ExcludesEveryMachine H →
      Cardinal.mk H < Cardinal.continuum →
      (¬ EffectivelyVerifiableInLimit H) ∧
      (¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p) ∧
      ¬ EffectivelyRefutableWithCertainty H) ∧
    (∀ f : ℕ → ℕ,
      (HasRandomizedNatRefutableWitnessFormat μ f ↔ Hyperarithmetical f) ∧
      (HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f)) ∧
    (∃ χ : Behaviour, ¬ Computable χ ∧
      ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω = χ) := by
  sorry

/-- “There is a non-computable χ for which {χ} can be verified with probability one by a computable judge.” (Theorem 21(d), §B.21) -/
theorem spec_21d_fails (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    ∃ χ : Behaviour, ¬ Computable χ ∧
      ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω = χ := by
  sorry

/-- “A questioning judge using randomness asks questions and gives verdicts as measurable functions of the coin sequence.” (Appendix A.6; Theorem 21(e), §B.21) -/
structure RandomizedQuestioningJudge where
  question : List (ℕ × Bool) → Behaviour → ℕ
  question_event : ∀ s q, MeasurableSet {r : Behaviour | question s r = q}
  verdict : List (ℕ × Bool) → Behaviour → Bool
  verdict_event : ∀ s b, MeasurableSet {r : Behaviour | verdict s r = b}
/-- “The questioning transcript uses the same infinite sequence of fair coin tosses.” (Appendix A.6; Theorem 21(e), §B.21) -/
def randomizedQuestioningTranscript (J : RandomizedQuestioningJudge)
    (ω r : Behaviour) : ℕ → List (ℕ × Bool)
  | 0 => []
  | n + 1 => let h := randomizedQuestioningTranscript J ω r n
             h ++ [(J.question h r, ω (J.question h r))]
/-- “For respondents without memory, every randomized questioning judge has a passive judge with the same yes-set for each sequence of tosses.” (Theorem 21(e), §B.21) -/
theorem spec_21e (J : RandomizedQuestioningJudge) :
    ∃ P : RandomizedMethod, ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  sorry

/-- “The hypothesis that the respondent is computable from x is verifiable in the limit.” (Proposition 18 and Theorem 22(c), §§B.18, B.22) -/
theorem spec_22c (x : NatBehaviour) :
    (∃ M : Method, VerifiesInLimit M
      {ω : Behaviour | OracleComputableFrom x ω}) ∧
    ¬ RelVerifiableInLimit x {ω : Behaviour | OracleComputableFrom x ω} ∧
    ¬ RelVerifiableInLimit x {ω : Behaviour | ¬ OracleComputableFrom x ω} := by
  sorry

/-- “The hypothesis that the respondent is computable from x is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥ₜ ∅″.” (Theorem 22(d), §B.22) -/
-- Not done: spec_22d. A coding of oracle Turing machines and their Turing jumps is not supplied.
/-- “The halting problem is an example of a high oracle.” (Theorem 22(d), §B.22) -/
-- Not done: spec_22d_halting, for the same reason as spec_22d; see ambiguities4.md.

/-- “K can be verified with reliability p by a computable randomized judge exactly if p ≤ 1/2; it cannot be verified with probability one, while ¬K can be verified with probability one.” (Theorem 22(e), §B.22) -/
theorem spec_22e (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        VerifiesWithReliability μ J K p) ↔ p ≤ 1 / 2) ∧
    (¬ ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∈ K) ∧
    (∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω ∉ K) := by
  sorry

/-- “Without witnesses, asserting exactly the true arithmetic sentences is effectively refutable in the limit.” (The sequence of true sentences after Theorem 22, §B.22) -/
noncomputable def TrueSentenceBehaviour (E : ArithmeticEnumeration) : Behaviour := by
  classical
  exact fun n => decide (TrueInNat (E.sentence n))
/-- “The hypothesis that the respondent asserts exactly the true sentences of arithmetic.” (The sequence of true sentences after Theorem 22, §B.22) -/
def ExactlyTrueSentencesHypothesis (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | ω = TrueSentenceBehaviour E}
/-- “The true-sentence hypothesis is effectively refutable in the limit, but effectively neither refutable with certainty nor verifiable in the limit.” (The sequence of true sentences after Theorem 22, §B.22) -/
theorem spec_22_truths (E : ArithmeticEnumeration) :
    EffectivelyRefutableInLimit (ExactlyTrueSentencesHypothesis E) ∧
    ¬ EffectivelyRefutableWithCertainty (ExactlyTrueSentencesHypothesis E) ∧
    ¬ EffectivelyVerifiableInLimit (ExactlyTrueSentencesHypothesis E) ∧
    (∃ M : Method, ¬ Computable M ∧
      VerifiesWithCertainty M (ExactlyTrueSentencesHypothesis E)ᶜ) ∧
    (∃ N : Method, ¬ Computable N ∧
      VerifiesInLimit N (ExactlyTrueSentencesHypothesis E)) := by
  sorry
