import Bridge3

/-!
# Questioning judges and respondents with memory: the specification and the repository

The definitions of `Challenge3.lean` on questioning (Appendix A.6, Theorems 16 and 17) are compared
with `Describability/Interactive.lean`. A questioning judge of the specification is a structure, in
the repository a pair (q, M); the transcripts are the same lists.
-/

open Describability Describability.CantorSpace Describability.Interactive

namespace Bridge3

/-! ## Respondents without memory (Theorem 16) -/

section NoMemory

variable {A : Type}

/-- The transcript of a respondent without memory. -/
theorem questioningTranscript_eq (q : List (ℕ × A) → ℕ) (σ : ℕ → A) (n : ℕ) :
    questioningTranscript q σ n = run q σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [questioningTranscript, run, ih]

#print axioms Bridge3.questioningTranscript_eq

/-- A passive observer verifies with certainty. -/
theorem passiveCertainty_iff (H : Set (ℕ → A)) :
    (∃ M : List A → Bool, PassiveVerifiesWithCertainty M H) ↔ SurelyVerifiableN H := by
  simp only [PassiveVerifiesWithCertainty, Bridge.map_range_eq]; rfl

#print axioms Bridge3.passiveCertainty_iff

/-- A passive observer verifies in the limit. -/
theorem passiveLimit_iff (H : Set (ℕ → A)) :
    (∃ M : List A → Bool, PassiveVerifiesInLimit M H) ↔ LimitVerifiableN H := by
  simp only [PassiveVerifiesInLimit, EventuallyYesOn, Bridge.map_range_eq]; rfl

#print axioms Bridge3.passiveLimit_iff

/-- A computable passive observer verifies with certainty. -/
theorem effPassiveCertainty_iff [Primcodable A] (H : Set (ℕ → A)) :
    (∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M H) ↔
      EffSurelyVerifiableN H := by
  simp only [PassiveVerifiesWithCertainty, Bridge.map_range_eq]; rfl

#print axioms Bridge3.effPassiveCertainty_iff

/-- A computable passive observer verifies in the limit. -/
theorem effPassiveLimit_iff [Primcodable A] (H : Set (ℕ → A)) :
    (∃ M : List A → Bool, Computable M ∧ PassiveVerifiesInLimit M H) ↔
      EffLimitVerifiableN H := by
  simp only [PassiveVerifiesInLimit, EventuallyYesOn, Bridge.map_range_eq]; rfl

#print axioms Bridge3.effPassiveLimit_iff

/-- A questioning judge verifies with certainty. -/
theorem questioningCertainty_iff (H : Set (ℕ → A)) :
    (∃ J : QuestioningJudge A, QuestioningVerifiesWithCertainty J H) ↔ IntSurelyVerifiable H := by
  simp only [QuestioningVerifiesWithCertainty, questioningTranscript_eq]
  exact ⟨fun ⟨J, h⟩ => ⟨J.question, J.verdict, h⟩, fun ⟨q, M, h⟩ => ⟨⟨q, M⟩, h⟩⟩

#print axioms Bridge3.questioningCertainty_iff

/-- A questioning judge verifies in the limit. -/
theorem questioningLimit_iff (H : Set (ℕ → A)) :
    (∃ J : QuestioningJudge A, QuestioningVerifiesInLimit J H) ↔ IntLimitVerifiable H := by
  simp only [QuestioningVerifiesInLimit, questioningTranscript_eq]
  exact ⟨fun ⟨J, h⟩ => ⟨J.question, J.verdict, h⟩, fun ⟨q, M, h⟩ => ⟨⟨q, M⟩, h⟩⟩

#print axioms Bridge3.questioningLimit_iff

/-- A computable questioning judge verifies with certainty. -/
theorem effQuestioningCertainty_iff [Primcodable A] (H : Set (ℕ → A)) :
    (∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
      QuestioningVerifiesWithCertainty J H) ↔ IntEffSurelyVerifiable H := by
  simp only [QuestioningVerifiesWithCertainty, questioningTranscript_eq]
  exact ⟨fun ⟨J, ⟨h1, h2⟩, h⟩ => ⟨J.question, J.verdict, h1, h2, h⟩,
    fun ⟨q, M, h1, h2, h⟩ => ⟨⟨q, M⟩, ⟨h1, h2⟩, h⟩⟩

#print axioms Bridge3.effQuestioningCertainty_iff

/-- A computable questioning judge verifies in the limit. -/
theorem effQuestioningLimit_iff [Primcodable A] (H : Set (ℕ → A)) :
    (∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
      QuestioningVerifiesInLimit J H) ↔ IntEffLimitVerifiable H := by
  simp only [QuestioningVerifiesInLimit, questioningTranscript_eq]
  exact ⟨fun ⟨J, ⟨h1, h2⟩, h⟩ => ⟨J.question, J.verdict, h1, h2, h⟩,
    fun ⟨q, M, h1, h2, h⟩ => ⟨⟨q, M⟩, ⟨h1, h2⟩, h⟩⟩

#print axioms Bridge3.effQuestioningLimit_iff

end NoMemory

/-- Σ¹₁ classes of behaviours with natural-number answers. -/
theorem sigma11NatClass_iff (H : Set NatBehaviour) : Sigma11NatClass H ↔ Sigma11Cl H := by
  simp only [Sigma11NatClass, Bridge.spec_natPrefix_eq]
  exact ⟨fun ⟨T, hT, h⟩ => ⟨fun a l => T (a, l), hT, h⟩,
    fun ⟨B, hB, h⟩ => ⟨fun p => B p.1 p.2, hB, h⟩⟩

#print axioms Bridge3.sigma11NatClass_iff

/-- A witness format with a further condition on the hypothesis: the functionals of the
specification and of the repository allow the same hypotheses. -/
theorem exists_format_iff (f : ℕ → ℕ) (P : Set NatBehaviour → Prop) :
    (∃ (Φ : TuringFunctional) (H : Set NatBehaviour), IsWitnessFormat f Φ H ∧ P H) ↔
      ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧ P H := by
  constructor
  · rintro ⟨Φ, H, h, hP⟩
    exact ⟨_, H, (Bridge.spec_isWitnessFormat_iff f Φ H).1 h, hP⟩
  · rintro ⟨Φ, H, h, hP⟩
    obtain ⟨Φ', h'⟩ := (Bridge.spec_exists_witnessFormat_iff f H).2 ⟨Φ, h⟩
    exact ⟨Φ', H, h', hP⟩

#print axioms Bridge3.exists_format_iff

/-- Theorem 14 for questioning judges: the three kinds of formats exist for the hyperarithmetical
functions. -/
theorem questioningFormats_iff (f : ℕ → ℕ) :
    (HasQuestioningRefutableWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningLimitWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningSigma11WitnessFormat f ↔ Hyperarithmetical f) := by
  rw [Bridge.spec_hyperarithmetical_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine (exists_format_iff f _).trans (Iff.trans ?_ thm14_iff.symm)
    exact exists₂_congr fun Φ H => and_congr_right fun _ =>
      (effQuestioningCertainty_iff Hᶜ).trans (intEffSurelyRefutable_iff H)
  · refine (exists_format_iff f _).trans (Iff.trans ?_ thm14_iff_limit.symm)
    exact exists₂_congr fun Φ H => and_congr_right fun _ =>
      (effQuestioningLimit_iff H).trans (intEffLimitVerifiable_iff H)
  · refine (exists_format_iff f _).trans (Iff.trans ?_ thm14_iff_sigma11.symm)
    exact exists₂_congr fun Φ H => and_congr_right fun _ => sigma11NatClass_iff H

#print axioms Bridge3.questioningFormats_iff

/-! ## Respondents with memory (Theorem 17) -/

section Memory

variable {A : Type}

/-- The transcript of a respondent with memory. -/
theorem memoryTranscript_eq (q : List (ℕ × A) → ℕ) (σ : MemoryRespondent A) (n : ℕ) :
    memoryTranscript q σ n = runM q σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [memoryTranscript, runM, ih]

#print axioms Bridge3.memoryTranscript_eq

/-- The answers of a respondent with memory. -/
theorem memoryAnswerSequence_eq (q : List (ℕ × A) → ℕ) (σ : MemoryRespondent A) :
    memoryAnswerSequence q σ = answers q σ := by
  funext n
  simp only [memoryAnswerSequence, memoryTranscript_eq, answers]

#print axioms Bridge3.memoryAnswerSequence_eq

/-- The whole transcript as one object. -/
theorem fullMemoryTranscript_eq (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent Bool) :
    FullMemoryTranscript q σ = runM q σ := funext (memoryTranscript_eq q σ)

#print axioms Bridge3.fullMemoryTranscript_eq

/-- The answer sequences received from the elements of H. -/
theorem memoryAnswerSequences_eq (q : List (ℕ × Bool) → ℕ) (H : Set (MemoryRespondent Bool)) :
    MemoryAnswerSequences q H = answers q '' H := by
  simp only [MemoryAnswerSequences, memoryAnswerSequence_eq]; rfl

#print axioms Bridge3.memoryAnswerSequences_eq

end Memory

/-! ## The judge who restarts the respondent (Theorem 17(c)) -/

/-- A conversation as one question of a respondent without memory. -/
def recode (h : List (ℕ × Bool)) : List (List ℕ × Bool) :=
  h.map fun p => (Denumerable.ofNat (List ℕ) p.1, p.2)

/-- The restarted conversations are the conversation with a respondent without memory whose
questions are the coded lists of questions. -/
theorem restartTranscript_eq (J : RestartingJudge) (σ : MemoryRespondent Bool) (n : ℕ) :
    restartTranscript J σ n = recode (run (fun h => Encodable.encode (J.query (recode h)))
      (fun c => σ (Denumerable.ofNat (List ℕ) c)) n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [restartTranscript, run, ih, recode]

#print axioms Bridge3.restartTranscript_eq

end Bridge3
