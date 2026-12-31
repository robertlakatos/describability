import Challenge
import Challenge2
open MeasureTheory
open scoped ENNReal
/-! Independent specification of the questioning-judge and oracle statements.
    Proofs are intentionally omitted as required by the task. -/
/-- “The judge consists of a questioning rule q, which gives the next question
from the transcript so far, and a verdict function M.” (Appendix A.6) -/
structure QuestioningJudge (A : Type) where
  question : List (ℕ × A) → ℕ
  verdict : List (ℕ × A) → Bool
/-- “A respondent without memory is a function σ : ℕ → A.” (Appendix A.6) -/
abbrev NoMemoryRespondent (A : Type) := ℕ → A
/-- “The transcript records the questions and answers so far.” (Appendix A.6) -/
def questioningTranscript {A : Type} (q : List (ℕ × A) → ℕ)
    (σ : NoMemoryRespondent A) : ℕ → List (ℕ × A)
  | 0 => []
  | n + 1 => let h := questioningTranscript q σ n
             h ++ [(q h, σ (q h))]
/-- “A method says ‘yes’ from some point on.” (Appendix A.3, for an arbitrary answer alphabet) -/
def EventuallyYesOn {A : Type} (M : List A → Bool) (ω : ℕ → A) : Prop :=
  ∃ N, ∀ n, N ≤ n → M ((List.range n).map ω) = true
/-- “A hypothesis is verifiable with certainty if the method says ‘yes’ after finitely many steps exactly on it.” (Appendix A.3, generalized alphabet) -/
def PassiveVerifiesWithCertainty {A : Type} (M : List A → Bool) (H : Set (ℕ → A)) : Prop :=
  ∀ ω, ω ∈ H ↔ ∃ n, M ((List.range n).map ω) = true
/-- “A hypothesis is verifiable in the limit if the method says ‘yes’ from some point on exactly on it.” (Appendix A.3, generalized alphabet) -/
def PassiveVerifiesInLimit {A : Type} (M : List A → Bool) (H : Set (ℕ → A)) : Prop :=
  ∀ ω, ω ∈ H ↔ EventuallyYesOn M ω
/-- “The questioning judge settles on ‘yes’ after finitely many rounds.” (Appendix A.3 and A.6) -/
def QuestioningVerifiesWithCertainty {A : Type} (J : QuestioningJudge A)
    (H : Set (ℕ → A)) : Prop :=
  ∀ σ, σ ∈ H ↔ ∃ n, J.verdict (questioningTranscript J.question σ n) = true
/-- “The questioning judge says ‘yes’ from some point on exactly when the respondent is in H.” (Appendices A.3 and A.6) -/
def QuestioningVerifiesInLimit {A : Type} (J : QuestioningJudge A)
    (H : Set (ℕ → A)) : Prop :=
  ∀ σ, σ ∈ H ↔ ∃ N, ∀ n, N ≤ n →
    J.verdict (questioningTranscript J.question σ n) = true
/-- “In the effective versions q and M are computable.” (Appendix A.6) -/
def ComputableQuestioningJudge {A : Type} [Primcodable A]
    (J : QuestioningJudge A) : Prop :=
  Computable J.question ∧ Computable J.verdict
/-- “Theorem 16: certainty verification is unchanged by a questioning judge, for arbitrary and computable judges.” (Theorem 16, §B.16) -/
theorem spec_16_certainty {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningVerifiesWithCertainty J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesWithCertainty M H) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningVerifiesWithCertainty J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M H) := by
  sorry
/-- “Theorem 16: limit verification is unchanged by a questioning judge, for arbitrary and computable judges.” (Theorem 16, §B.16) -/
theorem spec_16_limit {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningVerifiesInLimit J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesInLimit M H) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesInLimit M H) := by
  sorry
/-- “Refutable with certainty if its complement is verifiable with certainty.” (Appendix A.3, for questioning judges) -/
def QuestioningRefutesWithCertainty {A : Type} (J : QuestioningJudge A)
    (H : Set (ℕ → A)) : Prop := QuestioningVerifiesWithCertainty J Hᶜ
/-- “Theorem 16: refutability with certainty is unchanged by a questioning judge, for arbitrary and computable judges.” (Theorem 16, §B.16) -/
theorem spec_16_refutable {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningRefutesWithCertainty J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesWithCertainty M Hᶜ) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M Hᶜ) := by
  sorry
/-- “Theorems 1 and 2 also hold for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_thm1 :
    (∀ H : Set Behaviour, H.Nonempty →
      (∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J H) →
      ∃ ω, Computable ω ∧ ω ∈ H) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J K) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J Kᶜ) := by
  sorry
/-- “Theorem 2 also holds for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_thm2 :
    ¬ ∃ J : QuestioningJudge Bool,
      QuestioningVerifiesInLimit J {ω : Behaviour | ω ∉ K} := by
  sorry
/-- “Theorem 9 also holds for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_thm9 (H : Set Behaviour) (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ∨
      (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H)) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry
/-- “Corollary 10 also holds for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_cor10 (H : Set Behaviour) (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    (¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ∧
    (¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H) := by
  sorry
/-- “Theorem 14 also holds for questioning judges.” (Theorem 16, §B.16) -/
def HasQuestioningRefutableWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ J : QuestioningJudge ℕ, ComputableQuestioningJudge J ∧
      QuestioningRefutesWithCertainty J H
/-- “The same characterization holds for formats verifiable in the limit.” (Theorem 14, §B.14; transferred in Theorem 16, §B.16) -/
def HasQuestioningLimitWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ J : QuestioningJudge ℕ, ComputableQuestioningJudge J ∧
      QuestioningVerifiesInLimit J H
/-- “The same characterization holds for Σ¹₁ formats.” (Theorem 14, §B.14; transferred in Theorem 16, §B.16) -/
def HasQuestioningSigma11WitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧ Sigma11Definable H
/-- “A function has such a witness format exactly if it is hyperarithmetical.” (Theorem 14, §B.14; transferred in Theorem 16, §B.16) -/
theorem spec_16_thm14 (f : ℕ → ℕ) :
    (HasQuestioningRefutableWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningLimitWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningSigma11WitnessFormat f ↔ Hyperarithmetical f) := by
  sorry
/-- “A respondent with memory is a function σ : ℕ^{<ℕ} → A whose answer depends on all questions so far.” (Appendix A.6) -/

abbrev MemoryRespondent := List ℕ → Bool
/-- “The questioning rule gives the next question from the transcript so far.” (Appendix A.6, respondent with memory) -/
def memoryTranscript (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent) :
    ℕ → List (ℕ × Bool)
  | 0 => []
  | n + 1 => let h := memoryTranscript q σ n
             h ++ [(q h, σ (h.map Prod.fst))]
/-- “The sequence of answers of a respondent with memory.” (Theorem 17, §B.17) -/
def memoryAnswerSequence (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent) : ℕ → Bool :=
  fun n => σ ((memoryTranscript q σ n).map Prod.fst)
/-- “The judge settles on ‘yes’ from some point on for a respondent with memory.” (Theorem 17, §B.17) -/
def MemorySettlesYes (M : List (ℕ × Bool) → Bool)
    (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent) : Prop :=
  ∃ N, ∀ n, N ≤ n → M (memoryTranscript q σ n) = true
/-- “For every respondent σ there is a non-computable σ′ that gives the same transcript for the questions of q.” (Theorem 17(a), §B.17) -/
theorem spec_17a (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent) :
    ∃ σ' : MemoryRespondent, ¬ Computable σ' ∧
      ∀ n, memoryTranscript q σ' n = memoryTranscript q σ n := by
  sorry
/-- “There is no verdict based on the transcript that singles out exactly the non-computable respondents.” (Theorem 17(a), §B.17) -/
theorem spec_17a_verdict (q : List (ℕ × Bool) → ℕ) :
    ¬ ∃ M : List (ℕ × Bool) → Bool,
      ∀ σ : MemoryRespondent,
        MemorySettlesYes M q σ ↔ ¬ Computable σ := by
  sorry
/-- “No single respondent can be singled out from the transcript.” (Theorem 17(a), §B.17) -/
theorem spec_17a_single (q : List (ℕ × Bool) → ℕ) (σ₀ : MemoryRespondent) :
    ¬ ∃ M : List (ℕ × Bool) → Bool,
      ∀ σ : MemoryRespondent, MemorySettlesYes M q σ ↔ σ = σ₀ := by
  sorry
/-- “There is no verdict function M that settles on yes for no computable respondent but settles on yes for every respondent whose sequence of answers is non-computable.” (Theorem 17(b), §B.17) -/
theorem spec_17b (q : List (ℕ × Bool) → ℕ) :
    ¬ ∃ M : List (ℕ × Bool) → Bool,
      (∀ σ : MemoryRespondent, Computable σ → ¬ MemorySettlesYes M q σ) ∧
      (∀ σ : MemoryRespondent,
        ¬ Computable (memoryAnswerSequence q σ) → MemorySettlesYes M q σ) := by
  sorry
/-- “The judge may restart the respondent and can thus reach every branch of the tree of conversations.” (Theorem 17(c), §B.17) -/
structure RestartingJudge where
  query : List (List ℕ × Bool) → List ℕ
  verdict : List (List ℕ × Bool) → Bool
/-- “A restart queries the respondent at any finite history of questions.” (Theorem 17(c), §B.17) -/
def restartTranscript (J : RestartingJudge) (σ : MemoryRespondent) :
    ℕ → List (List ℕ × Bool)
  | 0 => []
  | n + 1 => let h := restartTranscript J σ n
             h ++ [(J.query h, σ (J.query h))]
/-- “The judge settles on ‘yes’ from some point on for every restarted transcript.” (Theorem 17(c), §B.17) -/
def RestartVerifiesInLimit (J : RestartingJudge) (H : Set MemoryRespondent) : Prop :=
  ∀ σ, σ ∈ H ↔ ∃ N, ∀ n, N ≤ n → J.verdict (restartTranscript J σ n) = true
/-- “Theorem 2 also holds if the judge may restart the respondent.” (Theorem 17(c), §B.17) -/
theorem spec_17c :
    ¬ ∃ J : RestartingJudge,
      RestartVerifiesInLimit J {σ : MemoryRespondent | ¬ Computable σ} := by
  sorry
/-- “A conversation transcript is the infinite sequence of question-answer pairs.” (Theorem 17, §B.17) -/

abbrev Conversation := ℕ → (ℕ × Bool)
/-- “A finite initial segment of the transcript.” (Theorem 17, §B.17) -/
def conversationPrefix (z : Conversation) (n : ℕ) : List (ℕ × Bool) :=
  (List.range n).map z
/-- “A method assigns a verdict to each finite initial segment of a transcript.” (Appendix A.3, applied to conversations) -/
def ConversationVerifiesWithCertainty (M : List (ℕ × Bool) → Bool)
    (H : Set Conversation) : Prop :=
  ∀ z, z ∈ H ↔ ∃ n, M (conversationPrefix z n) = true
/-- “A method says ‘yes’ from some point on exactly for the hypotheses it verifies in the limit.” (Appendix A.3, applied to conversations) -/
def ConversationVerifiesInLimit (M : List (ℕ × Bool) → Bool)
    (H : Set Conversation) : Prop :=
  ∀ z, z ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (conversationPrefix z n) = true
/-- “Part (a) of Theorem 1 remains true for hypotheses about the transcript with respondents that have memory.” (Paragraph after Theorem 17, §B.17) -/
theorem spec_17_thm1a (H : Set Conversation) (hne : H.Nonempty)
    (hverify : ∃ M : List (ℕ × Bool) → Bool, ConversationVerifiesWithCertainty M H) :
    ∃ z, Computable z ∧ z ∈ H := by
  sorry
/-- “Theorem 9 and Corollary 10 remain true for hypotheses about the transcript with respondents that have memory.” (Paragraph after Theorem 17, §B.17) -/
theorem spec_17_thm9 (H : Set Conversation) (hne : H.Nonempty)
    (hexcludes : ∀ z, z ∈ H → ¬ Computable z)
    (htestable : (∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesInLimit M H) ∨
      (∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesWithCertainty M Hᶜ)) :
    Cardinal.continuum ≤ Cardinal.mk H ∧
    (∀ H' : Set Conversation, H'.Nonempty →
      (∀ z, z ∈ H' → ¬ Computable z) → Cardinal.mk H' < Cardinal.continuum →
      (¬ ∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesInLimit M H') ∧
      (¬ ∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesWithCertainty M H'ᶜ)) := by
  sorry
/-- “A Turing functional is a computable procedure that may inspect finite prefixes of an oracle.” (Appendix B.13; relative-oracle formalization) -/

structure OracleTuringFunctional (α β : Type) [Primcodable α] [Primcodable β] where
  run : List ℕ × α → Option β
  run_computable : Computable run
  coherent : ∀ s t a b, (∃ u, t = s ++ u) → run (s, a) = some b → run (t, a) = some b
/-- “The notation χ ≤ₜ x means that χ is computable given x.” (Appendix A.6) -/
def OracleComputableFrom {α β : Type} [Primcodable α] [Primcodable β]
    (x : NatBehaviour) (f : α → β) : Prop :=
  ∃ Φ : OracleTuringFunctional α β, ∀ a, ∃ n,
    Φ.run (natPrefix x n, a) = some (f a)
/-- “Verifiable in the limit relative to x.” (Appendix A.6 and Proposition 18) -/
def RelVerifiableInLimit (x : NatBehaviour) (H : Set Behaviour) : Prop :=
  ∃ M : Method, OracleComputableFrom x M ∧ VerifiesInLimit M H
/-- “Refutable with certainty relative to x.” (Appendix A.6 and Proposition 18) -/
def RelRefutableWithCertainty (x : NatBehaviour) (H : Set Behaviour) : Prop :=
  ∃ M : Method, OracleComputableFrom x M ∧
    VerifiesWithCertainty M {ω : Behaviour | ω ∉ H}
/-- “Verifiable with certainty relative to x.” (Appendix A.6 and Proposition 18) -/
def RelVerifiableWithCertainty (x : NatBehaviour) (H : Set Behaviour) : Prop :=
  ∃ M : Method, OracleComputableFrom x M ∧ VerifiesWithCertainty M H
/-- “A hypothesis has one of the three testability properties by some method exactly if it has it effectively relative to a suitable x.” (Proposition 18(a), §B.18) -/
theorem spec_18a (H : Set Behaviour) :
    ((∃ M : Method, VerifiesWithCertainty M H) ↔
      ∃ x : NatBehaviour, RelVerifiableWithCertainty x H) ∧
    ((∃ M : Method, VerifiesInLimit M H) ↔
      ∃ x : NatBehaviour, RelVerifiableInLimit x H) ∧
    ((∃ M : Method, VerifiesWithCertainty M Hᶜ) ↔
      ∃ x : NatBehaviour, RelRefutableWithCertainty x H) := by
  sorry
/-- “Theorem 2 holds for every x: no judge with an oracle verifies non-computability in the limit.” (Proposition 18(b), §B.18) -/
theorem spec_18b :
    ∀ x : NatBehaviour,
      (¬ ∃ M : Method, OracleComputableFrom x M ∧
        VerifiesInLimit M {ω : Behaviour | ω ∉ K}) ∧
      (¬ ∃ M : Method,
        VerifiesInLimit M {ω : Behaviour | ¬ OracleComputableFrom x ω}) := by
  sorry
/-- “With yes-no answers the hypothesis {χ} is refutable with certainty relative to x exactly if χ ≤ₜ x.” (Proposition 18(c), §B.18) -/
theorem spec_18c (x : NatBehaviour) (χ : Behaviour) :
    (RelRefutableWithCertainty x {χ}) ↔ OracleComputableFrom x χ := by
  sorry
/-- “With yes-no answers the hypothesis {χ} is verifiable in the limit relative to x exactly if χ ≤ₜ x.” (Proposition 18(c), §B.18) -/
theorem spec_18c_limit (x : NatBehaviour) (χ : Behaviour) :
    (RelVerifiableInLimit x {χ}) ↔ OracleComputableFrom x χ := by
  sorry
/-- “Theorem 9 also holds relative to x for hypotheses that contain no sequence computable from x.” (Proposition 18(c), §B.18) -/
theorem spec_18c_thm9 (x : NatBehaviour) (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ OracleComputableFrom x ω)
    (htestable : RelVerifiableInLimit x H ∨ RelRefutableWithCertainty x H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry
/-- “A Σ¹₁ set relative to x is the projection of the branches of a computable tree with access to finite prefixes of x.” (Appendix A.5; relative version) -/
def Sigma11DefinableIn {α : Type} [Primcodable α]
    (x : NatBehaviour) (A : Set α) : Prop :=
  ∃ T : α × List ℕ × List ℕ → Bool, Computable T ∧
    ∀ a, a ∈ A ↔ ∃ y : NatBehaviour,
      ∀ n, T (a, natPrefix x n, natPrefix y n) = true
/-- “Hyperarithmetical in x means Δ¹₁ relative to x.” (Appendix A.5 and Proposition 18(d)) -/
def HyperarithmeticalIn (x : NatBehaviour) (f : ℕ → ℕ) : Prop :=
  Sigma11DefinableIn x {p : ℕ × ℕ | f p.1 = p.2} ∧
    Sigma11DefinableIn x ({p : ℕ × ℕ | f p.1 = p.2}ᶜ)
/-- “A witness format is effectively refutable with certainty relative to x.” (Proposition 18(d), §B.18) -/
def HasRelRefutableWitnessFormat (x : NatBehaviour) (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ M : NatMethod, OracleComputableFrom x M ∧
      ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true
/-- “A witness format is effectively verifiable in the limit relative to x.” (Proposition 18(d), §B.18) -/
def HasRelLimitWitnessFormat (x : NatBehaviour) (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ M : NatMethod, OracleComputableFrom x M ∧
      ∀ y, y ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (natPrefix y n) = true
/-- “The function f has such a witness format exactly if it is hyperarithmetical in x.” (Proposition 18(d), §B.18) -/
theorem spec_18d (x : NatBehaviour) (f : ℕ → ℕ) :
    (HasRelRefutableWitnessFormat x f ↔ HyperarithmeticalIn x f) ∧
    (HasRelLimitWitnessFormat x f ↔ HyperarithmeticalIn x f) := by
  sorry
/-- “Every f is certifiable for a judge with a suitable oracle.” (Proposition 18(d), §B.18) -/
theorem spec_18d_every (f : ℕ → ℕ) :
    ∃ x : NatBehaviour,
      HasRelRefutableWitnessFormat x f ∧ HasRelLimitWitnessFormat x f := by
  sorry
