import Bridge2

/-! The definitions of `Challenge4.lean`, copied word for word; the statements are proved in
`Solution4.lean`. That the copy agrees with the specification is checked by Comparator. -/

open MeasureTheory
open scoped ENNReal

/-- “Each of the three GHZ devices sees all earlier question pairs but only its
own current question.” (Theorem 19(a), §B.19; revised wording) -/
abbrev GHZSeparatedDevice := List (Bool × Bool) → Bool → Bool

/-- “The three separated devices each answer their own question.”
(Theorem 19(a), §B.19) -/
abbrev GHZSeparatedDevices := Fin 3 → GHZSeparatedDevice

/-- “The devices may know all earlier question pairs.” (Theorem 19(a), §B.19) -/
def ghzAllPastQuestions (z : ℕ → Bool × Bool) (n : ℕ) : List (Bool × Bool) :=
  (List.range n).map z

/-- “The three separated GHZ devices win a round exactly when their XOR answer
is x∨y.” (Appendix A.7; Theorem 19(a), §B.19) -/
def GHZSeparatedWinsEveryRound (D : GHZSeparatedDevices)
    (z : ℕ → Bool × Bool) : Prop :=
  ∀ n,
    boolXor (boolXor (D 0 (ghzAllPastQuestions z n) (z n).1)
      (D 1 (ghzAllPastQuestions z n) (z n).2))
      (D 2 (ghzAllPastQuestions z n) (boolXor (z n).1 (z n).2)) =
        ((z n).1 || (z n).2)

/-- “Every question is won by at least one answer table.” (Theorem 19(c), §B.19) -/
def EveryQuestionHasWinningTable {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) : Prop :=
  ∀ q, ∃ t : AnswerTable d Q A, G t q = true

/-- “A non-local model sees the full current question and chooses an answer table.”
(Theorem 19(c), §B.19) -/
abbrev FullQuestionModel (d : ℕ) (Q A Question : Type) :=
  Question → AnswerTable d Q A

/-- “The full-question model wins every round on the input.” (Theorem 19(c), §B.19) -/
def FullQuestionWinsEveryRound {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (N : FullQuestionModel d Q A Question) : Prop :=
  ∀ n, G (N (z n)) (z n) = true

/-- “Finite initial segments of a question sequence.” (Appendix A.7) -/
def questionSeqPrefix {Question : Type} (z : ℕ → Question) (n : ℕ) :
    List Question := (List.range n).map z

/-- “A passive method assigns a verdict to each finite initial segment of questions.”
(Appendices A.3 and A.7) -/
abbrev QuestionMethod (Question : Type) := List Question → Bool

/-- “The method says yes from some point on.” (Appendix A.3) -/
def QuestionEventuallyYes {Question : Type} (M : QuestionMethod Question)
    (z : ℕ → Question) : Prop :=
  ∃ N, ∀ n, N ≤ n → M (questionSeqPrefix z n) = true

/-- “A hypothesis is verifiable in the limit exactly when M says yes from some
point on.” (Appendix A.3) -/
def QuestionVerifiesInLimit {Question : Type} (M : QuestionMethod Question)
    (H : Set (ℕ → Question)) : Prop :=
  ∀ z, z ∈ H ↔ QuestionEventuallyYes M z

/-- “A hypothesis is verifiable with certainty exactly when M says yes after a
finite number of observations.” (Appendix A.3) -/
def QuestionVerifiesWithCertainty {Question : Type} (M : QuestionMethod Question)
    (H : Set (ℕ → Question)) : Prop :=
  ∀ z, z ∈ H ↔ ∃ n, M (questionSeqPrefix z n) = true

/-- “Effective limit verification for question sequences.” (Appendix A.3) -/
def EffectivelyQuestionVerifiableInLimit {Question : Type} [Primcodable Question]
    (H : Set (ℕ → Question)) : Prop :=
  ∃ M : QuestionMethod Question, Computable M ∧ QuestionVerifiesInLimit M H

/-- “Effective refutation with certainty for question sequences.” (Appendix A.3) -/
def EffectivelyQuestionRefutableWithCertainty {Question : Type}
    [Primcodable Question] (H : Set (ℕ → Question)) : Prop :=
  ∃ M : QuestionMethod Question, Computable M ∧ QuestionVerifiesWithCertainty M Hᶜ

/-- “A distribution of questions assigns nonnegative weights summing to one.”
(Appendix A.7; Theorem 20, §B.20) -/
def IsQuestionDistribution {Question : Type} [Fintype Question]
    (ν : Question → ℝ) : Prop :=
  (∀ q, 0 ≤ ν q) ∧ (∑ q, ν q = 1)

/-- “The classical value is the greatest winning probability of a fixed answer table.”
(Appendix A.7; Theorem 20, §B.20) -/
noncomputable def ClassicalValue {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    [Fintype Question] (G : Game d Q A Question) (ν : Question → ℝ) : ℝ :=
  sSup {p : ℝ | ∃ t : AnswerTable d Q A,
    p = ∑ q : Question, if G t q = true then ν q else 0}

/-- “The sequence of round outcomes of a local model on input z.”
(Theorem 20, §B.20) -/
def ModelWinningBehaviour {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : Behaviour :=
  fun n => G (M (questionHistory z n)) (z n)

/-- “The fraction of wins in the first n rounds.” (Theorem 20, §B.20) -/
noncomputable def ObservedWinningRate (w : Behaviour) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ((Finset.filter (fun k : ℕ => w k = true) (Finset.range n)).card : ℝ) /
      (n : ℝ)

/-- “The upper limit of the winning rate.” (Theorem 20, §B.20) -/
noncomputable def ObservedUpperWinningRate (w : Behaviour) : ℝ :=
  sInf {a : ℝ | ∃ N, ∀ n, N ≤ n → ObservedWinningRate w n ≤ a}

/-- “The lower limit of the winning rate.” (Theorem 20, §B.20) -/
noncomputable def ObservedLowerWinningRate (w : Behaviour) : ℝ :=
  sSup {a : ℝ | ∃ N, ∀ n, N ≤ n → a ≤ ObservedWinningRate w n}

/-- “The winning rate of a local model after n rounds.” (Theorem 20, §B.20) -/
noncomputable def WinningRate {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) (n : ℕ) : ℝ :=
  ObservedWinningRate (ModelWinningBehaviour G z M) n

/-- “The upper limit of a local model’s winning rate.” (Theorem 20(a), §B.20) -/
noncomputable def UpperWinningRate {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : ℝ :=
  ObservedUpperWinningRate (ModelWinningBehaviour G z M)

/-- “A guessing rule names a set of questions before each round.” (Appendix A.7) -/
abbrev QuestionGuessingRule (Question : Type) := List Question → Question → Bool

/-- “The expected number of hits under ν in the first n rounds.”
(Appendix A.7; Theorem 20, §B.20) -/
def ExpectedHits {Question : Type} [Fintype Question]
    (ν : Question → ℝ) (g : QuestionGuessingRule Question)
    (z : ℕ → Question) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    ∑ q : Question, if g (questionSeqPrefix z k) q = true then ν q else 0

/-- “The actual number of hits in the first n rounds.” (Appendix A.7) -/
def ActualHits {Question : Type} (g : QuestionGuessingRule Question)
    (z : ℕ → Question) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    if g (questionSeqPrefix z k) (z k) = true then 1 else 0

/-- “The input is ν-stochastic if no computable rule naming sets of questions
persistently hits less often than expected, up to o(n).” (Appendix A.7) -/
def NuStochastic {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (z : ℕ → Question) (ν : Question → ℝ) : Prop :=
  ∀ g : QuestionGuessingRule Question, Computable g →
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n →
      ExpectedHits ν g z n - ActualHits g z n ≤ ε * (n : ℝ)

/-- “The common i.i.d. question law has distribution ν in every round and
independent coordinates.” (Theorem 20(c), §B.20) -/
def IsIIDQuestionLaw {Question : Type} [Fintype Question] [DecidableEq Question]
    [MeasurableSpace Question] [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsQuestionDistribution ν ∧
    ∀ n (t : Fin n → Question),
      MeasurableSet {z : ℕ → Question |
        questionSeqPrefix z n = List.ofFn t} ∧
      μ {z : ℕ → Question | questionSeqPrefix z n = List.ofFn t} =
        ∏ i, ENNReal.ofReal (ν (t i))

/-- “The hypothesis that the lower limit of the winning rate is greater than
rational c is effectively verifiable in the limit.” (Theorem 20(e), §B.20) -/
noncomputable def LowerRateHypothesis (w : Behaviour) (c : ℚ) : Prop :=
  (c : ℝ) < ObservedLowerWinningRate w

/-- “The hypothesis that the upper limit of the winning rate is greater than c.”
(Theorem 20(e), §B.20) -/
noncomputable def UpperRateHypothesis (w : Behaviour) (c : ℚ) : Prop :=
  (c : ℝ) < ObservedUpperWinningRate w
