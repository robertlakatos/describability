import Mathlib
open MeasureTheory
open scoped ENNReal
/-- Technical addition (Claude Code, not the author of the specification): functions from a finite
type have a `Primcodable` instance, needed to state `Computable` for answer tables. -/
noncomputable instance primcodableFinArrow {α β : Type} [Fintype α] [DecidableEq α]
    [Primcodable β] : Primcodable (α → β) :=
  Primcodable.ofEquiv (Fin (Fintype.card α) → β) ((Fintype.equivFin α).arrowCongr (Equiv.refl β))
/-!
# Independent formal specification — first part, version 2
Only the statements requested for the first part are included.  Proofs are
intentionally omitted; every theorem below ends in `by sorry`.
-/
/-- “A behaviour is a sequence ω ∈ {0,1}^ℕ.” (Appendix A.1) -/
abbrev Behaviour := ℕ → Bool

/-- “A behaviour has finite initial segments ω↾n.” (Appendix A.1) -/
def boolPrefix (ω : Behaviour) (n : ℕ) : List Bool :=
  (List.range n).map ω
/-- “A method (M) assigns a verdict to every finite initial segment.” (Appendix A.3) -/
abbrev Method := List Bool → Bool

/-- “A method says ‘yes’ from some point on.” (Appendix A.3) -/
def EventuallySaysYes (M : Method) (ω : Behaviour) : Prop :=
  ∃ N, ∀ n, N ≤ n → M (boolPrefix ω n) = true
/-- “A hypothesis H is verifiable in the limit if ω ∈ H exactly when M says ‘yes’ from some point on.” (Appendix A.3) -/
def VerifiesInLimit (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ EventuallySaysYes M ω
/-- “A hypothesis H is verifiable with certainty if a method says ‘yes’ after finitely many steps exactly when ω ∈ H.” (Appendix A.3) -/
def VerifiesWithCertainty (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ ∃ n, M (boolPrefix ω n) = true
/-- “If M must be computable, the testability is effective.” (Appendix A.3) -/
def EffectivelyVerifiableInLimit (H : Set Behaviour) : Prop :=
  ∃ M : Method, Computable M ∧ VerifiesInLimit M H
/-- “Refutable with certainty if its complement is verifiable with certainty.” (Appendix A.3) -/
def EffectivelyRefutableWithCertainty (H : Set Behaviour) : Prop :=
  ∃ M : Method, Computable M ∧
    VerifiesWithCertainty M {ω : Behaviour | ω ∉ H}
/-- “Computable behaviour: there is a program that prints exactly ω.” (Appendix A.1) -/
def K : Set Behaviour := {ω | Computable ω}

/-- “For a fixed non-computable function f, ω gives the correct value of f on every question.” (Appendix A.1) -/
def KK (f : ℕ → Bool) : Set Behaviour := {ω | ∀ n, ω n = f n}

/-- “The property ¬K cannot be verified even in the limit, neither by a computable nor by a non-computable method.” (Theorem 2, §B.2) -/
theorem spec_2 :
    ¬ ∃ M : Method, VerifiesInLimit M {ω : Behaviour | ω ∉ K} := by
  sorry

/-- “Let H be a non-empty hypothesis that excludes every machine and is effectively verifiable in the limit. Then H contains continuum many behaviours. The same holds if H is effectively refutable with certainty.” (Theorem 9, §B.9) -/
theorem spec_9 (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : EffectivelyVerifiableInLimit H ∨
      EffectivelyRefutableWithCertainty H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- “If a non-empty hypothesis that excludes every machine admits fewer than continuum many behaviours, then effectively it is neither verifiable in the limit nor refutable with certainty.” (Corollary 10, §B.10) -/
theorem spec_10 (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ EffectivelyVerifiableInLimit H ∧
      ¬ EffectivelyRefutableWithCertainty H := by
  sorry

/-- “For every non-computable f the property KK_f is not effectively verifiable even in the limit.” (Corollary 10, §B.10) -/
theorem spec_10_KK (f : ℕ → Bool) (hf : ¬ Computable f) :
    ¬ EffectivelyVerifiableInLimit (KK f) := by
  sorry

/-- “A behaviour is a sequence y ∈ ℕ^ℕ that encodes the answers and the witnesses.” (Appendix B.13) -/
abbrev NatBehaviour := ℕ → ℕ

/-- “The first n entries of a natural-number behaviour.” (Appendix B.13) -/
def natPrefix (y : NatBehaviour) (n : ℕ) : List ℕ :=
  (List.range n).map y
/-- “A witness format uses a Turing functional Φ.” (Appendix B.13) -/
structure TuringFunctional where
  run : List ℕ × ℕ → Option ℕ
  computable_run : Computable run
  coherent : ∀ (s t : List ℕ) (n a : ℕ),
    (∃ u, t = s ++ u) → run (s, n) = some a → run (t, n) = some a
/-- “For every y ∈ H, Φʸ is total and Φʸ = f.” (Appendix B.13) -/
def IsWitnessFormat (f : ℕ → ℕ) (Φ : TuringFunctional)
    (H : Set NatBehaviour) : Prop :=
  H.Nonempty ∧ ∀ y, y ∈ H → ∀ n, ∃ k,
    Φ.run (natPrefix y k, n) = some (f n)
/-- “A method assigns a verdict to every finite initial segment.” (Appendix B.13, natural-number answer behaviours) -/
abbrev NatMethod := List ℕ → Bool

/-- “The set of branches of a computable tree is effectively refutable with certainty.” (Appendix B.13) -/
def EffectivelyRefutableNatWithCertainty (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, Computable M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true
/-- “A Σ¹₁ set is the projection of the branches of a computable tree on finite natural-number sequences.” (Appendix A.5) -/
def Sigma11Definable {α : Type} [Primcodable α] (A : Set α) : Prop :=
  ∃ T : α × List ℕ → Bool, Computable T ∧
    ∀ a, a ∈ A ↔ ∃ x : NatBehaviour,
      ∀ n, T (a, natPrefix x n) = true
/-- “The hyperarithmetical properties are exactly the Δ¹₁ properties.” (Appendix A.5) -/
def Delta11Definable {α : Type} [Primcodable α] (A : Set α) : Prop :=
  Sigma11Definable A ∧ Sigma11Definable (Aᶜ)
/-- “A function is hyperarithmetical.” (Appendix A.5; Suslin–Kleene characterization applied to the graph of a function) -/
def Hyperarithmetical (f : ℕ → ℕ) : Prop :=
  Delta11Definable {p : ℕ × ℕ | f p.1 = p.2}
/-- “The function f has a witness format in which H is effectively refutable with certainty.” (Theorem 14, §B.14) -/
def HasEffectivelyRefutableWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
    IsWitnessFormat f Φ H ∧ EffectivelyRefutableNatWithCertainty H
/-- “f has a witness format in which H is effectively refutable with certainty exactly if f is hyperarithmetical.” (Theorem 14, §B.14) -/
theorem spec_14 (f : ℕ → ℕ) :
    HasEffectivelyRefutableWitnessFormat f ↔ Hyperarithmetical f := by
  sorry

/-- “A question profile gives each device its own question.” (Appendix A.7) -/
abbrev QuestionProfile (d : ℕ) (Q : Type) := Fin d → Q

/-- “An answer table gives every device's answer to each of its possible own questions.” (Appendix A.7) -/
abbrev AnswerTable (d : ℕ) (Q A : Type) := Fin d → Q → A

/-- “A game says which table wins on which question.” (Appendix A.7) -/
abbrev Game (d : ℕ) (Q A Question : Type) :=
  AnswerTable d Q A → Question → Bool
/-- “In every round the local model fixes an answer table on the basis of the earlier questions.” (Appendix A.7) -/
abbrev LocalModel (d : ℕ) (Q A Question : Type) :=
  List Question → AnswerTable d Q A
/-- “The earlier questions form the transcript so far.” (Appendix A.7) -/
def questionHistory {Question : Type} (z : ℕ → Question) (n : ℕ) : List Question :=
  (List.range n).map z
/-- “The question sequence z is unguessable if every computable guessing rule is right at least once.” (Appendix A.7) -/
def Unguessable {Question : Type} [Primcodable Question]
    (z : ℕ → Question) : Prop :=
  ∀ g : List Question → Question, Computable g →
    ∃ n, g (questionHistory z n) = z n
/-- “A local model wins every round on z.” (Theorem 19, §B.19) -/
def WinsEveryRound {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : Prop :=
  ∀ n, G (M (questionHistory z n)) (z n) = true
/-- “If z is unguessable and a local model wins every round on z, the model is not computable.” (Theorem 19(a), §B.19) -/
theorem spec_19a {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (z : ℕ → Question) (M : LocalModel d Q A Question)
    (hunguessable : Unguessable z) (hwins : WinsEveryRound G z M) :
    ¬ Computable M := by
  sorry

/-- “In the GHZ game this is also true of three separate devices: they cannot all be machines.” (Theorem 19(a), §B.19) -/
abbrev GHZDevice := List Bool → Bool → Bool

/-- “The three separated devices each give an answer to their own question.” (Appendix A.7, GHZ game) -/
abbrev GHZDevices := Fin 3 → GHZDevice

/-- “The GHZ questions are x, y and x ⊕ y.” (Appendix A.7) -/
def boolXor (a b : Bool) : Bool := if a then !b else b

/-- “The GHZ questions are x, y and x ⊕ y.” (Appendix A.7) -/
def ghzQuestionProfile (q : Bool × Bool) : QuestionProfile 3 Bool :=
  fun i => if i.val = 0 then q.1 else if i.val = 1 then q.2 else boolXor q.1 q.2
/-- “The CHSH devices receive questions x and y.” (Appendix A.7) -/
def chshQuestionProfile (q : Bool × Bool) : QuestionProfile 2 Bool :=
  fun i => if i.val = 0 then q.1 else q.2
/-- “In CHSH they win if a ⊕ b = x ∧ y.” (Appendix A.7) -/
def chshGame (t : AnswerTable 2 Bool Bool) (q : Bool × Bool) : Bool :=
  decide (boolXor (t 0 q.1) (t 1 q.2) = (q.1 && q.2))
/-- “In GHZ they win if a ⊕ b ⊕ c = x ∨ y.” (Appendix A.7) -/
def ghzGame (t : AnswerTable 3 Bool Bool) (q : Bool × Bool) : Bool :=
  decide (boolXor (boolXor (t 0 q.1) (t 1 q.2))
    (t 2 (boolXor q.1 q.2)) = (q.1 || q.2))
/-- “In both games every table loses on at least one question.” (Appendix A.7) “The one-question-scarcity condition of Theorem 19(b) holds for CHSH.” -/
theorem chsh_game_conditions :
    (∀ t : AnswerTable 2 Bool Bool, ∃ q, chshGame t q = false) ∧
    (∀ q, ∃ t : AnswerTable 2 Bool Bool,
      ∀ q', q' ≠ q → chshGame t q' = true) := by
  sorry

/-- “In both games every table loses on at least one question.” (Appendix A.7) “The one-question-scarcity condition of Theorem 19(b) holds for GHZ.” -/
theorem ghz_game_conditions :
    (∀ t : AnswerTable 3 Bool Bool, ∃ q, ghzGame t q = false) ∧
    (∀ q, ∃ t : AnswerTable 3 Bool Bool,
      ∀ q', q' ≠ q → ghzGame t q' = true) := by
  sorry

/-- “In the GHZ game three separate devices cannot all be machines.” (Theorem 19(a), §B.19) -/
def ghzDeviceHistory (z : ℕ → Bool × Bool) (i : Fin 3) (n : ℕ) : List Bool :=
  (List.range n).map (fun k => ghzQuestionProfile (z k) i)
/-- “Three separate devices that win every round in GHZ.” (Theorem 19(a), §B.19; each device's answer uses only its own question history and current question) -/
def GHZDevicesWinEveryRound (D : GHZDevices) (z : ℕ → Bool × Bool) : Prop :=
  ∀ n,
    boolXor
      (boolXor (D 0 (ghzDeviceHistory z 0 n) (z n).1)
        (D 1 (ghzDeviceHistory z 1 n) (z n).2))
      (D 2 (ghzDeviceHistory z 2 n) (boolXor (z n).1 (z n).2)) =
        ((z n).1 || (z n).2)
/-- “In the GHZ game, three separate devices that win every round cannot all be machines.” (Theorem 19(a), §B.19) -/
theorem spec_19a_GHZ (z : ℕ → Bool × Bool) (D : GHZDevices)
    (hunguessable : Unguessable z) (hwins : GHZDevicesWinEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  sorry

/-- “If for every question there is a table that wins on all the others, a computable local model wins every round on z exactly if z is not unguessable.” (Theorem 19(b), §B.19) -/
theorem spec_19b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (honeQuestionCanBeSacrificed :
      ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧ WinsEveryRound G z M) ↔
      ¬ Unguessable z := by
  sorry

/-- “The one-question-scarcity condition holds for CHSH and GHZ.” (Theorem 19(b), §B.19) -/
theorem spec_19b_CHSH (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 2 Bool Bool (Bool × Bool),
      Computable M ∧ WinsEveryRound chshGame z M) ↔ ¬ Unguessable z := by
  sorry

/-- “The one-question-scarcity condition holds for CHSH and GHZ.” (Theorem 19(b), §B.19) -/
theorem spec_19b_GHZ (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 3 Bool Bool (Bool × Bool),
      Computable M ∧ WinsEveryRound ghzGame z M) ↔ ¬ Unguessable z := by
  sorry

/-- “Besides the answers so far, the judge also reads an infinite sequence of fair coin tosses.” (Appendix A.6) -/
structure RandomizedMethod where
  question : List Bool → Behaviour → ℕ
  question_event : ∀ s q, MeasurableSet {r : Behaviour | question s r = q}
  verdict : List Bool → Behaviour → Bool
  verdict_event : ∀ s b, MeasurableSet {r : Behaviour | verdict s r = b}
/-- “The law of the fair coin assigns probability 2⁻ⁿ to each length-n cylinder.” (Appendix A.6) -/
def IsFairCoinMeasure (μ : MeasureTheory.Measure Behaviour) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    ∀ s : List Bool,
      μ {r : Behaviour | boolPrefix r s.length = s} =
        ((2 : ℝ≥0∞) ^ s.length)⁻¹
/-- “Pω is the probability that for respondent ω the judge finally settles on yes.” (Appendix A.6) -/
def SettledYesEvent (J : RandomizedMethod) (ω : Behaviour) : Set Behaviour :=
  {r | ∃ N, ∀ n, N ≤ n → J.verdict (boolPrefix ω n) r = true}
/-- “Each question and verdict is an event, that is, has a probability.” (Appendix A.6; measurability of the eventual ‘yes’ event follows from the measurability of the individual verdict events.) -/
theorem settledYesEvent_measurable (J : RandomizedMethod) (ω : Behaviour) :
    MeasurableSet (SettledYesEvent J ω) := by
  sorry

/-- “Pω is the probability that for respondent ω the judge finally settles on yes.” (Appendix A.6) -/
def ProbabilityOfYes (μ : MeasureTheory.Measure Behaviour)
    (J : RandomizedMethod) (ω : Behaviour) : ℝ :=
  (μ (SettledYesEvent J ω)).toReal
/-- “For a computable judge, the questions and verdicts are events automatically.” (Appendix A.6; finite-oracle computation of each output) -/
def ComputableRandomizedMethod (J : RandomizedMethod) : Prop :=
  ∃ qrun : List Bool × List Bool → Option ℕ,
    ∃ vrun : List Bool × List Bool → Option Bool,
      Computable qrun ∧ Computable vrun ∧
      (∀ s u v q, (∃ w, v = u ++ w) → qrun (s, u) = some q →
        qrun (s, v) = some q) ∧
      (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b →
        vrun (s, v) = some b) ∧
      (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
      (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))
/-- “If a < b, Pω ≥ b on H and Pω ≤ a outside H, then H is verifiable in the limit without randomness; if the judge is computable, effectively so.” (Theorem 21(a), §B.21) -/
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

/-- “K is verifiable in the limit by some non-computable method.” (Theorem 22(a), §B.22) -/
theorem spec_22a : ∃ M : Method, ¬ Computable M ∧ VerifiesInLimit M K := by
  sorry

/-- “K is not effectively verifiable in the limit.” (Theorem 22(b), §B.22) -/
theorem spec_22b :
    ¬ EffectivelyVerifiableInLimit K ∧
      (∀ M : Method, Computable M →
        (∀ ω, Computable ω → EventuallySaysYes M ω) →
        ∃ s : List Bool, ∀ t : List Bool,
          (∃ u, t = s ++ u) → M t = true) := by
  sorry

