import Challenge
import Challenge2
import Challenge3

open MeasureTheory
open scoped ENNReal

/-! Independent specification of the separated-device and winning-rate statements.
    Proofs are intentionally omitted as required by the task. -/

/-- “Each device may know all earlier questions, but of the current one only its own.” (Theorem 19(a), §B.19) -/
abbrev GHZSeparatedDevice := List (Bool × Bool) → Bool → Bool
/-- “The three devices receive their own current GHZ question and all earlier questions.” (Theorem 19(a), §B.19) -/
abbrev GHZSeparatedDevices := Fin 3 → GHZSeparatedDevice
/-- “The three devices may know all earlier question pairs.” (Theorem 19(a), §B.19) -/
def ghzAllPastQuestions (z : ℕ → Bool × Bool) (n : ℕ) : List (Bool × Bool) :=
  (List.range n).map z
/-- “In the GHZ game the devices win if the XOR of their answers is x OR y.” (Appendix A.7; Theorem 19(a), §B.19) -/
def GHZSeparatedWinsEveryRound (D : GHZSeparatedDevices) (z : ℕ → Bool × Bool) : Prop :=
  ∀ n,
    boolXor (boolXor (D 0 (ghzAllPastQuestions z n) (z n).1)
      (D 1 (ghzAllPastQuestions z n) (z n).2))
      (D 2 (ghzAllPastQuestions z n) (boolXor (z n).1 (z n).2)) =
        ((z n).1 || (z n).2)
/-- “In the GHZ game this is also true of three separate devices: they cannot all be machines. Each device may know all earlier questions, but of the current one only its own.” (Theorem 19(a), §B.19) -/
theorem spec_19a_devices (z : ℕ → Bool × Bool) (D : GHZSeparatedDevices)
    (hunguessable : Unguessable z) (hwins : GHZSeparatedWinsEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  sorry

/-- “Every question is won by at least one answer table.” (Theorem 19(c), §B.19) -/
def EveryQuestionHasWinningTable {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) : Prop :=
  ∀ q, ∃ t : AnswerTable d Q A, G t q = true
/-- “A non-local model sees the full current question and chooses an answer table.” (Theorem 19(c), §B.19) -/
abbrev FullQuestionModel (d : ℕ) (Q A Question : Type) := Question → AnswerTable d Q A
/-- “The full-question model wins every round on the input.” (Theorem 19(c), §B.19) -/
def FullQuestionWinsEveryRound {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (N : FullQuestionModel d Q A Question) : Prop :=
  ∀ n, G (N (z n)) (z n) = true
/-- “If every question is won by at least one table, then for every input there is a local model that wins every round.” (Theorem 19(c), §B.19) -/
theorem spec_19c {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) :
    EveryQuestionHasWinningTable G →
      ∀ z : ℕ → Question, ∃ M : LocalModel d Q A Question, WinsEveryRound G z M := by
  sorry
/-- “This condition is also necessary.” (Theorem 19(c), §B.19) -/
theorem spec_19c_necessary {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question)
    (h : ∀ z : ℕ → Question, ∃ M : LocalModel d Q A Question,
      WinsEveryRound G z M) : EveryQuestionHasWinningTable G := by
  sorry
/-- “In that case there is also a computable, non-local model that sees the full question and always wins.” (Theorem 19(c), §B.19) -/
theorem spec_19c_nonlocal {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (h : EveryQuestionHasWinningTable G) :
    ∃ N : FullQuestionModel d Q A Question, Computable N ∧
      ∀ z : ℕ → Question, FullQuestionWinsEveryRound G z N := by
  sorry

/-- “Finite initial segments of a question sequence.” (Appendix A.7; Theorem 19(d), §B.19) -/
def questionSeqPrefix {Q : Type} (z : ℕ → Q) (n : ℕ) : List Q :=
  (List.range n).map z
/-- “A passive method assigns a verdict to each finite initial segment of questions.” (Appendix A.3; Theorems 19–20, §B.19–B.20) -/
abbrev QuestionMethod (Q : Type) := List Q → Bool
/-- “The method says yes from some point on.” (Appendix A.3; Theorems 19–20) -/
def QuestionEventuallyYes {Q : Type} (M : QuestionMethod Q) (z : ℕ → Q) : Prop :=
  ∃ N, ∀ n, N ≤ n → M (questionSeqPrefix z n) = true
/-- “A hypothesis is verifiable in the limit exactly when the method says yes from some point on.” (Appendix A.3; Theorems 19–20) -/
def QuestionVerifiesInLimit {Q : Type} (M : QuestionMethod Q) (H : Set (ℕ → Q)) : Prop :=
  ∀ z, z ∈ H ↔ QuestionEventuallyYes M z
/-- “A hypothesis is verifiable with certainty exactly when the method says yes after finitely many steps.” (Appendix A.3; Theorems 19–20) -/
def QuestionVerifiesWithCertainty {Q : Type} (M : QuestionMethod Q) (H : Set (ℕ → Q)) : Prop :=
  ∀ z, z ∈ H ↔ ∃ n, M (questionSeqPrefix z n) = true
/-- “Effectively verifiable in the limit.” (Appendix A.3; Theorems 19–20) -/
def EffectivelyQuestionVerifiableInLimit {Q : Type} [Primcodable Q]
    (H : Set (ℕ → Q)) : Prop :=
  ∃ M : QuestionMethod Q, Computable M ∧ QuestionVerifiesInLimit M H
/-- “Effectively refutable with certainty.” (Appendix A.3; Theorems 19–20) -/
def EffectivelyQuestionRefutableWithCertainty {Q : Type} [Primcodable Q]
    (H : Set (ℕ → Q)) : Prop :=
  ∃ M : QuestionMethod Q, Computable M ∧ QuestionVerifiesWithCertainty M Hᶜ
/-- “If there are at least two questions, an unguessable input is not computable, and unguessability cannot be verified in the limit.” (Theorem 19(d), §B.19) -/
theorem spec_19d {Q : Type} [Fintype Q] [DecidableEq Q] [Primcodable Q]
    (hcard : 2 ≤ Fintype.card Q) (z : ℕ → Q) (hu : Unguessable z) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Q,
        QuestionVerifiesInLimit M {w : ℕ → Q | Unguessable w} := by
  sorry
/-- “The hypothesis that the devices win every round is effectively refutable with certainty.” (Theorem 19(e), §B.19) -/
theorem spec_19e :
    ∃ M : Method, Computable M ∧
      VerifiesWithCertainty M {w : Behaviour | ∃ n, w n = false} := by
  sorry

/-- “A distribution of questions assigns nonnegative weights summing to one.” (Appendix A.7; Theorem 20, §B.20) -/
def IsQuestionDistribution {Q : Type} [Fintype Q] (ν : Q → ℝ) : Prop :=
  (∀ q, 0 ≤ ν q) ∧ (∑ q, ν q = 1)
/-- “The classical value is the greatest winning probability of a fixed answer table.” (Appendix A.7; Theorem 20, §B.20) -/
noncomputable def ClassicalValue {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (G : Game d Q A Question) (ν : Question → ℝ) : ℝ :=
  sSup {p : ℝ | ∃ t : AnswerTable d Q A,
    p = ∑ q, ν q * (if G t q then 1 else 0)}
/-- “The winning rate is the proportion of rounds won in the first n rounds.” (Theorem 20, §B.20) -/
def WinningRate {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) (n : ℕ) : ℝ :=
  ((Finset.range n).filter (fun k => G (M (questionHistory z k)) (z k)).card : ℝ) / n
/-- “The upper limit of the winning rate.” (Theorem 20(a), §B.20) -/
noncomputable def UpperWinningRate {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : ℝ :=
  sInf {a : ℝ | ∃ N, ∀ n, N ≤ n → WinningRate G z M n ≤ a}
/-- “The lower limit of the winning rate.” (Theorem 20(e), §B.20) -/
noncomputable def LowerWinningRate {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : ℝ :=
  sSup {a : ℝ | ∃ N, ∀ n, N ≤ n → a ≤ WinningRate G z M n}
/-- “The observed win/loss sequence determines the empirical winning rate.” (Theorem 20(e), §B.20) -/
def ObservedWinningRate (w : Behaviour) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun k => w k = true)).card : ℝ) / n
/-- “The lower limit of the observed winning rate.” (Theorem 20(e), §B.20) -/
noncomputable def ObservedLowerWinningRate (w : Behaviour) : ℝ :=
  sSup {a : ℝ | ∃ N, ∀ n, N ≤ n → a ≤ ObservedWinningRate w n}
/-- “The upper limit of the observed winning rate.” (Theorem 20(e), §B.20) -/
noncomputable def ObservedUpperWinningRate (w : Behaviour) : ℝ :=
  sInf {a : ℝ | ∃ N, ∀ n, N ≤ n → ObservedWinningRate w n ≤ a}
/-- “The expected number of hits in the first n rounds under ν.” (Appendix A.7; Theorem 20, §B.20) -/
def ExpectedHits {Q : Type} [Fintype Q]
    (ν : Question → ℝ) (g : List Question → Finset Question)
    (z : ℕ → Question) (n : ℕ) : ℝ :=
  ∑ k in Finset.range n, ∑ q in g (questionHistory z k), ν q
/-- “The actual number of hits in the first n rounds.” (Appendix A.7; Theorem 20, §B.20) -/
def ActualHits {Q : Type} [DecidableEq Q] (g : List Q → Finset Q) (z : ℕ → Q) (n : ℕ) : ℝ :=
  ((Finset.range n).filter (fun k => z k ∈ g (questionSeqPrefix z k)).card : ℝ)
/-- “The input is ν-stochastic if no computable rule naming sets of questions persistently hits less often than expected, up to o(n).” (Appendix A.7; Theorem 20, §B.20) -/
def NuStochastic {Q : Type} [Fintype Q] [DecidableEq Q] [Primcodable Q]
    (z : ℕ → Q) (ν : Q → ℝ) : Prop :=
  ∀ g : List Q → Finset Q, Computable g → ∀ ε : ℝ, 0 < ε →
    ∃ N, ∀ n, N ≤ n →
      ExpectedHits ν g z n - ActualHits g z n ≤ ε * n
/-- “If z is ν-stochastic and the upper limit of the winning rate exceeds the classical value, the local model is not computable.” (Theorem 20(a), §B.20) -/
theorem spec_20a {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (ν : Question → ℝ) (hν : IsQuestionDistribution ν)
    (z : ℕ → Question) (M : LocalModel d Q A Question)
    (hstoch : NuStochastic z ν)
    (hwin : ClassicalValue G ν < UpperWinningRate G z M) : ¬ Computable M := by
  sorry
/-- “For uniform ν, some computable local model exceeds the classical value on z exactly if z is not ν-stochastic.” (Theorem 20(b), §B.20) -/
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
/-- “For every other ν there is an input on which this equivalence fails.” (Theorem 20(b), §B.20) -/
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
/-- “The i.i.d. law has the same distribution ν in every round and independent coordinates.” (Theorem 19 probabilistic version and Theorem 20(c), §§B.19–B.20) -/
def IsIIDQuestionLaw {Q : Type} [Fintype Q] [DecidableEq Q]
    (μ : Measure (ℕ → Q)) (ν : Q → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsQuestionDistribution ν ∧
    ∀ n (t : Fin n → Q),
      μ {z : ℕ → Q | questionSeqPrefix z n = List.ofFn t} =
        ∏ i, ENNReal.ofReal (ν (t i))

/-- “For independently drawn questions according to ν, the input is ν-stochastic with probability one.” (Theorem 20(c), §B.20) -/
theorem spec_20c {Q : Type} [Fintype Q] [DecidableEq Q] [Primcodable Q]
    (μ : Measure (ℕ → Q)) (ν : Q → ℝ)
    (hν : IsQuestionDistribution ν)
    (hIID : IsIIDQuestionLaw μ ν) :
    μ {z : ℕ → Q | NuStochastic z ν} = 1 := by
  sorry
/-- “A local model fixed in advance exceeds the classical value by at least ε after n rounds with probability at most exp(−ε²n/4).” (Theorem 20(c), §B.20) -/
theorem spec_20c_fixed {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hν : IsQuestionDistribution ν) (hIID : IsIIDQuestionLaw μ ν)
    (G : Game d Q A Question) (M : LocalModel d Q A Question)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) (n : ℕ) :
    μ {z : ℕ → Question |
      ClassicalValue G ν + ε ≤ WinningRate G z M n} ≤
        ENNReal.ofReal (Real.exp (-(ε ^ 2 * n) / 4)) := by
  sorry
/-- “If no question has probability one, a ν-stochastic input is not computable, and no method verifies ν-stochasticity in the limit.” (Theorem 20(d), §B.20) -/
theorem spec_20d {Q : Type} [Fintype Q] [DecidableEq Q] [Primcodable Q]
    (ν : Question → ℝ) (hν : IsQuestionDistribution ν)
    (hnontrivial : ∀ q, ν q < 1) (z : ℕ → Question)
    (hstoch : NuStochastic z ν) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | NuStochastic w ν} := by
  sorry
/-- “The lower-limit winning-rate hypothesis is effectively verifiable in the limit; with possible wins and losses it is not refutable in the limit and can be neither verified nor refuted with certainty. The upper-limit formulation is not verifiable in the limit.” (Theorem 20(e), §B.20) -/
theorem spec_20e {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    EffectivelyVerifiableInLimit
      {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w} ∧
    ((∃ t q, G t q = true) → (∃ t q, G t q = false) →
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w}) ∧
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | (c : ℝ) < ObservedUpperWinningRate w})) := by
  sorry

/-- “If questions are drawn independently from a common distribution giving every question positive probability, the input is unguessable almost surely; no computable local model wins all rounds, even if chosen after seeing the input; and each fixed local model loses almost surely.” (The probabilistic version after Theorem 19, §B.19) -/
theorem spec_19_random {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (μ : Measure (ℕ → Question)) (ν : Question → ℝ)
    (hIID : IsIIDQuestionLaw μ ν) (hpositive : ∀ q, 0 < ν q)
    (G : Game d Q A Question) (hlose : ∀ t, ∃ q, G t q = false) :
    μ {z | Unguessable z} = 1 ∧
    μ {z | ∀ M : LocalModel d Q A Question,
      Computable M → ¬ WinsEveryRound G z M} = 1 ∧
    ∀ M : LocalModel d Q A Question, μ {z | ¬ WinsEveryRound G z M} = 1 := by
  sorry

/-- “Table B1 gives the testability of winning every round, lower and upper limiting winning rates, unguessability, and ν-stochasticity.” (Table B1, §B.20) -/
theorem spec_B1 {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (G : Game d Q A Question) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ((∃ t q, G t q = true) → (∃ t q, G t q = false) →
      (¬ ∃ V : Method, VerifiesWithCertainty V
        {w : Behaviour | ∀ n, w n = true}) ∧
      (∃ V : Method, Computable V ∧ VerifiesWithCertainty V
        {w : Behaviour | ∃ n, w n = false}) ∧
      (∃ V : Method, Computable V ∧ VerifiesInLimit V
        {w : Behaviour | ∀ n, w n = true}) ∧
      EffectivelyVerifiableInLimit
        {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w} ∧
      (¬ ∃ V : Method, Computable V ∧ VerifiesWithCertainty V
        {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w}) ∧
      (¬ ∃ V : Method, Computable V ∧ VerifiesWithCertainty V
        {w : Behaviour | (c : ℝ) < ObservedLowerWinningRate w}ᶜ) ∧
      (¬ ∃ V : Method, Computable V ∧ VerifiesWithCertainty V
        {w : Behaviour | (c : ℝ) < ObservedUpperWinningRate w}) ∧
      (¬ ∃ V : Method, Computable V ∧ VerifiesWithCertainty V
        {w : Behaviour | (c : ℝ) < ObservedUpperWinningRate w}ᶜ) ∧
      (¬ ∃ V : Method, VerifiesInLimit V
        {w : Behaviour | (c : ℝ) < ObservedUpperWinningRate w})) ∧
    (2 ≤ Fintype.card Question →
      (¬ ∃ V : QuestionMethod Question, Computable V ∧ QuestionVerifiesWithCertainty V
        {z : ℕ → Question | Unguessable z}) ∧
      (¬ ∃ V : QuestionMethod Question, Computable V ∧ QuestionVerifiesWithCertainty V
        {z : ℕ → Question | Unguessable z}ᶜ) ∧
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesInLimit V {z : ℕ → Question | Unguessable z})) ∧
    (∀ ν : Question → ℝ, IsQuestionDistribution ν → (∀ q, ν q < 1) →
      (¬ ∃ V : QuestionMethod Question, Computable V ∧ QuestionVerifiesWithCertainty V
        {z : ℕ → Question | NuStochastic z ν}) ∧
      (¬ ∃ V : QuestionMethod Question, Computable V ∧ QuestionVerifiesWithCertainty V
        {z : ℕ → Question | NuStochastic z ν}ᶜ) ∧
      (¬ ∃ V : QuestionMethod Question,
        QuestionVerifiesInLimit V {z : ℕ → Question | NuStochastic z ν})) := by
  sorry
