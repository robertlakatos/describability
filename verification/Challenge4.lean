import Challenge3b

open MeasureTheory
open scoped ENNReal

/-! Separated devices, stochastic inputs and winning rates. This version corrects
    the finite-question types, the probability-space assumptions, and the scope
    of the B1 table. -/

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

/-- “In the GHZ game, three separate devices winning every round on an
unguessable input cannot all be machines.” (Theorem 19(a), §B.19) -/
theorem spec_19a_devices (z : ℕ → Bool × Bool) (D : GHZSeparatedDevices)
    (hunguessable : Unguessable z) (hwins : GHZSeparatedWinsEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  sorry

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
  sorry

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
  sorry

/-- “If every question has a winning table, a computable non-local model that sees
the full question always wins.” (Theorem 19(c), §B.19) -/
theorem spec_19c_nonlocal {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (h : EveryQuestionHasWinningTable G) :
    ∃ N : FullQuestionModel d Q A Question, Computable N ∧
      ∀ z : ℕ → Question, FullQuestionWinsEveryRound G z N := by
  sorry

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

/-- “If there are at least two questions, an unguessable input is non-computable,
and unguessability cannot be verified in the limit.” (Theorem 19(d), §B.19) -/
theorem spec_19d {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (hcard : 2 ≤ Fintype.card Question)
    (z : ℕ → Question) (hu : Unguessable z) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | Unguessable w} := by
  sorry

/-- “The hypothesis that the devices win every round is effectively refutable
with certainty.” (Theorem 19(e), §B.19) -/
theorem spec_19e :
    EffectivelyRefutableWithCertainty {w : Behaviour | ∀ n, w n = true} := by
  sorry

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
  ∑ k in Finset.range n,
    ∑ q : Question, if g (questionSeqPrefix z k) q = true then ν q else 0

/-- “The actual number of hits in the first n rounds.” (Appendix A.7) -/
def ActualHits {Question : Type} (g : QuestionGuessingRule Question)
    (z : ℕ → Question) (n : ℕ) : ℝ :=
  ∑ k in Finset.range n,
    if g (questionSeqPrefix z k) (z k) = true then 1 else 0

/-- “The input is ν-stochastic if no computable rule naming sets of questions
persistently hits less often than expected, up to o(n).” (Appendix A.7) -/
def NuStochastic {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (z : ℕ → Question) (ν : Question → ℝ) : Prop :=
  ∀ g : QuestionGuessingRule Question, Computable g →
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n →
      ExpectedHits ν g z n - ActualHits g z n ≤ ε * (n : ℝ)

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
  sorry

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
  sorry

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
  sorry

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

/-- “If questions are drawn independently according to ν, the input is ν-stochastic
with probability one.” (Theorem 20(c), §B.20) -/
theorem spec_20c {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] [MeasurableSpace Question]
    [MeasurableSpace (ℕ → Question)]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν) :
    μ {z : ℕ → Question | NuStochastic z ν} = 1 := by
  sorry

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
  sorry

/-- “If no question has probability one, a ν-stochastic input is non-computable,
and no method verifies ν-stochasticity in the limit.” (Theorem 20(d), §B.20) -/
theorem spec_20d {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν) (hnontrivial : ∀ q, ν q < 1)
    (z : ℕ → Question) (hstoch : NuStochastic z ν) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | NuStochastic w ν} := by
  sorry

/-- “The hypothesis that the lower limit of the winning rate is greater than
rational c is effectively verifiable in the limit.” (Theorem 20(e), §B.20) -/
noncomputable def LowerRateHypothesis (w : Behaviour) (c : ℚ) : Prop :=
  (c : ℝ) < ObservedLowerWinningRate w

/-- “The hypothesis that the upper limit of the winning rate is greater than c.”
(Theorem 20(e), §B.20) -/
noncomputable def UpperRateHypothesis (w : Behaviour) (c : ℚ) : Prop :=
  (c : ℝ) < ObservedUpperWinningRate w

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
  sorry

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
  sorry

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
  sorry
