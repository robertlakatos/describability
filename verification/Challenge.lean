import Mathlib

open MeasureTheory

/-!
# Independent formal specification: first part

The file records the first-part statements from Appendix B.  Proofs are
intentionally omitted, as required by the specification task.
-/

/-- A behaviour is an infinite sequence of yes/no answers. (Appendix A.1) -/
abbrev Behaviour := ℕ → Bool

/-- The first `n` answers of a behaviour. (Appendix A.1) -/
def boolPrefix (ω : Behaviour) (n : ℕ) : List Bool :=
  (List.range n).map ω

/-- A method assigns a yes/no verdict to each finite transcript. (Appendix A.3) -/
abbrev Method := List Bool → Bool

/-- `s` is an initial segment of `t`. (Appendix A.1) -/
def ListPrefix {α : Type} (s t : List α) : Prop :=
  ∃ u, t = s ++ u

/-- A method verifies a hypothesis with certainty when it says yes at some
finite stage exactly for the behaviours in the hypothesis. (Appendix A.3) -/
def VerifiesWithCertainty (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ ∃ n, M (boolPrefix ω n) = true

/-- A method verifies a hypothesis in the limit when it eventually says yes
exactly for the behaviours in the hypothesis. (Appendix A.3) -/
def VerifiesInLimit (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (boolPrefix ω n) = true

/-- Effective verification in the limit requires a computable method. (Appendix A.3) -/
def EffectivelyVerifiableInLimit (H : Set Behaviour) : Prop :=
  ∃ M : Method, Computable M ∧ VerifiesInLimit M H

/-- Effective refutation with certainty is effective verification of the complement.
(Appendix A.3) -/
def EffectivelyRefutableWithCertainty (H : Set Behaviour) : Prop :=
  ∃ M : Method, Computable M ∧
    VerifiesWithCertainty M {ω : Behaviour | ω ∉ H}

/-- `K` is the set of behaviours computable in the sense of Turing. (Appendix A.1) -/
def K : Set Behaviour := {ω | Computable ω}

/-- The property `KK_f`: every answer agrees with the fixed function `f`. (Appendix A.1) -/
def KK (f : ℕ → Bool) : Set Behaviour :=
  {ω | ∀ n, ω n = f n}

/-- “The property ¬K cannot be verified even in the limit, neither by a
computable nor by a non-computable method.” (Theorem 2, §B.2) -/
theorem spec_2 :
    ¬ ∃ M : Method, VerifiesInLimit M {ω : Behaviour | ω ∉ K} := by
  sorry

/-- “Let H ⊆ {0,1}^ℕ be a non-empty hypothesis that excludes every machine
(H ∩ K = ∅) and is effectively verifiable in the limit. Then H contains
continuum many behaviours. The same holds if H is effectively refutable with
certainty.” (Theorem 9, §B.9) -/
theorem spec_9 (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : EffectivelyVerifiableInLimit H ∨
      EffectivelyRefutableWithCertainty H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- “If a non-empty hypothesis that excludes every machine admits fewer than
continuum many behaviours, then effectively it is neither verifiable in the
limit nor refutable with certainty.” (Corollary 10, §B.10) -/
theorem spec_10 (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ EffectivelyVerifiableInLimit H ∧
      ¬ EffectivelyRefutableWithCertainty H := by
  sorry

/-- “In particular, for every non-computable f the property KK_f is not
effectively verifiable even in the limit.” (Corollary 10, §B.10) -/
theorem spec_10_KK (f : ℕ → Bool) (hf : ¬ Computable f) :
    ¬ EffectivelyVerifiableInLimit (KK f) := by
  sorry

/-- A behaviour with natural-number answers, as used for witness formats.
(Appendix B.13) -/
abbrev NatBehaviour := ℕ → ℕ

/-- The first `n` entries of a natural-number behaviour. (Appendix B.13) -/
def natPrefix (y : NatBehaviour) (n : ℕ) : List ℕ :=
  (List.range n).map y

/-- A Turing functional is represented by a computable finite-oracle
computation whose output, once produced, is stable under extending the oracle
prefix. (Appendix B.13) -/
structure TuringFunctional where
  /-- The finite computation: input prefix and output coordinate map to an
  optional output value. -/
  run : List ℕ × ℕ → Option ℕ
  /-- The finite computation is algorithmic. -/
  computable_run : Computable run
  /-- An output remains unchanged when more oracle information is supplied. -/
  coherent : ∀ (s t : List ℕ) (n a : ℕ),
    ListPrefix s t → run (s, n) = some a → run (t, n) = some a

/-- The usual witness-format condition: on every behaviour in `H`, the
functional computes all values of `f` from finite oracle prefixes.
(Appendix B.13) -/
def IsWitnessFormat (f : ℕ → ℕ) (Φ : TuringFunctional)
    (H : Set NatBehaviour) : Prop :=
  H.Nonempty ∧ ∀ y, y ∈ H → ∀ n, ∃ k,
    Φ.run (natPrefix y k, n) = some (f n)

/-- A natural-number-answer method. (Appendix B.13) -/
abbrev NatMethod := List ℕ → Bool

/-- Effective refutation with certainty for hypotheses of natural-number
behaviours. (Appendix B.13) -/
def EffectivelyRefutableNatWithCertainty (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, Computable M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true

/-- A set is lightface Σ¹₁-definable when it is the projection of the branches
of a computable tree on finite natural-number sequences. (Appendix A.5) -/
def Sigma11Definable {α : Type} [Encodable α] (A : Set α) : Prop :=
  ∃ T : α × List ℕ → Bool, Computable T ∧
    ∀ a, a ∈ A ↔ ∃ x : NatBehaviour,
      ∀ n, T (a, natPrefix x n) = true

/-- A set is lightface Δ¹₁-definable when it and its complement are both
lightface Σ¹₁-definable. (Appendix A.5) -/
def Delta11Definable {α : Type} [Encodable α] (A : Set α) : Prop :=
  Sigma11Definable A ∧ Sigma11Definable (Aᶜ)

/-- A function is called hyperarithmetical when its graph is lightface Δ¹₁.
This uses the Suslin–Kleene characterization stated in Appendix A.5. -/
def Hyperarithmetical (f : ℕ → ℕ) : Prop :=
  Delta11Definable {p : ℕ × ℕ | f p.1 = p.2}

/-- A function has an effectively refutable witness format. (Theorem 14,
§B.14; witness formats are defined in §B.13) -/
def HasEffectivelyRefutableWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
    IsWitnessFormat f Φ H ∧ EffectivelyRefutableNatWithCertainty H

/-- “Consequently, f has a witness format in which H is effectively
refutable with certainty exactly if f is hyperarithmetical.” (Theorem 14,
§B.14) -/
theorem spec_14 (f : ℕ → ℕ) :
    HasEffectivelyRefutableWitnessFormat f ↔ Hyperarithmetical f := by
  sorry

/-- A question profile gives each of the separated devices its own question.
(Appendix A.7) -/
abbrev QuestionProfile (d : ℕ) (Q : Type) := Fin d → Q

/-- An answer table gives every device's answer to each of its own possible
questions. (Appendix A.7) -/
abbrev AnswerTable (d : ℕ) (Q A : Type) := Fin d → Q → A

/-- A game assigns a win/loss verdict to an answer table and a question
profile. (Appendix A.7) -/
abbrev Game (d : ℕ) (Q A : Type) :=
  AnswerTable d Q A → QuestionProfile d Q → Bool

/-- A local model chooses an answer table from the earlier question profiles.
(Appendix A.7) -/
abbrev LocalModel (d : ℕ) (Q A : Type) :=
  List (QuestionProfile d Q) → AnswerTable d Q A

/-- The transcript of the first `n` question profiles of an input. (Appendix A.7) -/
def questionHistory {d : ℕ} {Q : Type}
    (z : ℕ → QuestionProfile d Q) (n : ℕ) : List (QuestionProfile d Q) :=
  (List.range n).map z

/-- An input is unguessable when every computable rule for guessing the next
question from the previous questions is correct at least once. (Appendix A.7) -/
def Unguessable {d : ℕ} {Q : Type} [Encodable Q]
    (z : ℕ → QuestionProfile d Q) : Prop :=
  ∀ g : List (QuestionProfile d Q) → QuestionProfile d Q,
    Computable g → ∃ n, g (questionHistory z n) = z n

/-- A local model wins every round on `z`. (Theorem 19, §B.19) -/
def WinsEveryRound {d : ℕ} {Q A : Type}
    (G : Game d Q A) (z : ℕ → QuestionProfile d Q)
    (M : LocalModel d Q A) : Prop :=
  ∀ n, G (M (questionHistory z n)) (z n) = true

/-- “If the input z is unguessable and a local model wins every round on z,
then the model is not computable.” (Theorem 19(a), §B.19) -/
theorem spec_19a {d : ℕ} {Q A : Type}
    [Fintype Q] [DecidableEq Q] [Encodable Q]
    [Fintype A] [DecidableEq A] [Encodable A]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (z : ℕ → QuestionProfile d Q)
    (M : LocalModel d Q A)
    (hunguessable : Unguessable z)
    (hwins : WinsEveryRound G z M) :
    ¬ Computable M := by
  sorry

/-- “If for every question of G there is a table that wins on all the others,
then a computable local model that wins every round on z exists exactly if z
is not unguessable.” (Theorem 19(b), §B.19) -/
theorem spec_19b {d : ℕ} {Q A : Type}
    [Fintype Q] [DecidableEq Q] [Encodable Q]
    [Fintype A] [DecidableEq A] [Encodable A]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (honeQuestionCanBeSacrificed :
      ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (z : ℕ → QuestionProfile d Q) :
    (∃ M : LocalModel d Q A, Computable M ∧ WinsEveryRound G z M) ↔
      ¬ Unguessable z := by
  sorry

/-- A randomized judge gives a verdict from the finite answer transcript and
an infinite fair-coin sequence. (Appendix A.6) -/
structure RandomizedMethod where
  /-- Verdict after the observed finite transcript, using the coin sequence. -/
  verdict : List Bool → Behaviour → Bool
  /-- The event that the judge eventually settles on yes is measurable. -/
  settledYes_measurable : ∀ ω : Behaviour,
    MeasurableSet {r : Behaviour | ∃ N, ∀ n, N ≤ n →
      verdict (boolPrefix ω n) r = true}

/-- A measure on coin sequences is fair when it is a probability measure and
every length-`n` cylinder has probability `2⁻ⁿ`. (Appendix A.6) -/
def IsFairCoinMeasure (μ : MeasureTheory.Measure Behaviour) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    ∀ s : List Bool,
      μ {r : Behaviour | boolPrefix r s.length = s} =
        ((2 : ℝ≥0∞) ^ s.length)⁻¹

/-- The probability that a randomized judge eventually settles on yes for a
fixed behaviour. (Appendix A.6) -/
def ProbabilityOfYes (μ : MeasureTheory.Measure Behaviour)
    (J : RandomizedMethod) (ω : Behaviour) : ℝ :=
  (μ {r : Behaviour | ∃ N, ∀ n, N ≤ n →
    J.verdict (boolPrefix ω n) r = true}).toReal

/-- A randomized method is computable when each verdict is produced by a
computable finite-oracle procedure on the coin sequence. (Appendix A.6) -/
def ComputableRandomizedMethod (J : RandomizedMethod) : Prop :=
  ∃ run : List Bool × List Bool → Option Bool,
    Computable run ∧
    (∀ s u v b, ListPrefix u v → run (s, u) = some b →
      run (s, v) = some b) ∧
    (∀ s r, ∃ k, run (s, boolPrefix r k) = some (J.verdict s r))

/-- “If there are a < b such that P_ω ≥ b for every ω ∈ H and P_ω ≤ a for
every ω ∉ H, then H is verifiable in the limit without randomness as well.
If the judge is computable, then effectively so.” (Theorem 21(a), §B.21) -/
theorem spec_21a (μ : MeasureTheory.Measure Behaviour)
    (hfair : IsFairCoinMeasure μ)
    (J : RandomizedMethod) (H : Set Behaviour)
    (a b : ℝ) (hab : a < b)
    (hinside : ∀ ω, ω ∈ H → b ≤ ProbabilityOfYes μ J ω)
    (houtside : ∀ ω, ω ∉ H → ProbabilityOfYes μ J ω ≤ a) :
    (∃ M : Method, VerifiesInLimit M H) ∧
      (ComputableRandomizedMethod J →
        ∃ M : Method, Computable M ∧ VerifiesInLimit M H) := by
  sorry

/-- A method eventually says yes on `ω`. (Appendix A.3) -/
def EventuallySaysYes (M : Method) (ω : Behaviour) : Prop :=
  ∃ N, ∀ n, N ≤ n → M (boolPrefix ω n) = true

/-- “K is verifiable in the limit by some non-computable method.” (Theorem
22(a), §B.22) -/
theorem spec_22a :
    ∃ M : Method, VerifiesInLimit M K := by
  sorry

/-- “K is not effectively verifiable in the limit. Moreover, if a computable
method settles on ‘yes’ for every computable respondent, then there is a finite
initial segment such that it says ‘yes’ to all its continuations.” (Theorem
22(b), §B.22) -/
theorem spec_22b :
    ¬ EffectivelyVerifiableInLimit K ∧
      (∀ M : Method, Computable M →
        (∀ ω, Computable ω → EventuallySaysYes M ω) →
        ∃ s : List Bool, ∀ t : List Bool,
          ListPrefix s t → M t = true) := by
  sorry
