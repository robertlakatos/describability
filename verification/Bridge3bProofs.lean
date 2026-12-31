import Bridge3b
import Bridge2cReindex

/-!
# The bridges for `Challenge3b.lean`

Memory respondents that answer with natural numbers: the specification's transcripts and answer
sequences are those of the repository, and so are the witness formats. A computable function is
computable from every oracle.
-/

open Describability

namespace Bridge3b

/-- The transcripts are the same. -/
theorem spec_memoryTranscript_eq {A : Type} (q : List (ℕ × A) → ℕ) (σ : MemoryRespondent A) (n : ℕ) :
    memoryTranscript q σ n = Interactive.runM q σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [memoryTranscript, Interactive.runM, ih]

#print axioms Bridge3b.spec_memoryTranscript_eq

/-- The answer sequences are the same. -/
theorem spec_memoryAnswerSequence_eq {A : Type} (q : List (ℕ × A) → ℕ) (σ : MemoryRespondent A) :
    memoryAnswerSequence q σ = Interactive.answers q σ := by
  funext n
  simp only [memoryAnswerSequence, Interactive.answers, spec_memoryTranscript_eq]

#print axioms Bridge3b.spec_memoryAnswerSequence_eq

/-- A functional of the specification that reads f from the answers of H gives one of the
repository, and conversely. -/
theorem spec_memoryIsWitnessFormat_iff (f : ℕ → ℕ) (q : List (ℕ × ℕ) → ℕ)
    (H : Set (MemoryRespondent ℕ)) :
    (∃ Φ, MemoryIsWitnessFormat f Φ q H) ↔ ∃ Φ : List ℕ → ℕ → Option ℕ, Computable₂ Φ ∧
      H.Nonempty ∧ ∀ σ ∈ H, ∀ n, Outputs Φ (Interactive.answers q σ) n (f n) := by
  have key := Bridge.spec_exists_witnessFormat_iff f (Interactive.answers q '' H)
  simp only [IsWitnessFormat, CertFormat, Set.image_nonempty, Set.forall_mem_image] at key
  simp only [MemoryIsWitnessFormat, spec_memoryAnswerSequence_eq]
  exact key

#print axioms Bridge3b.spec_memoryIsWitnessFormat_iff

/-- Memory formats of the specification, with the judge written as a pair. -/
theorem spec_memoryFormat_iff (f : ℕ → ℕ)
    (P : QuestioningJudge ℕ → Set (MemoryRespondent ℕ) → Prop) :
    (∃ Φ : TuringFunctional, ∃ q : List (ℕ × ℕ) → ℕ, ∃ H : Set (MemoryRespondent ℕ),
      MemoryIsWitnessFormat f Φ q H ∧ ∃ J : QuestioningJudge ℕ,
        J.question = q ∧ ComputableQuestioningJudge J ∧ P J H) ↔
    ∃ (q : List (ℕ × ℕ) → ℕ) (M : List (ℕ × ℕ) → Bool)
      (Φ : List ℕ → ℕ → Option ℕ) (H : Set (List ℕ → ℕ)), Computable q ∧ Computable M ∧
        Computable₂ Φ ∧ H.Nonempty ∧ P ⟨q, M⟩ H ∧
          ∀ σ ∈ H, ∀ n, Outputs Φ (Interactive.answers q σ) n (f n) := by
  constructor
  · rintro ⟨Φ, _, H, h, ⟨q, M⟩, rfl, ⟨hq, hM⟩, hP⟩
    obtain ⟨Φ', h1, h2, h3⟩ := (spec_memoryIsWitnessFormat_iff f q H).1 ⟨Φ, h⟩
    exact ⟨q, M, Φ', H, hq, hM, h1, h2, hP, h3⟩
  · rintro ⟨q, M, Φ, H, hq, hM, h1, h2, hP, h3⟩
    obtain ⟨Φ', h⟩ := (spec_memoryIsWitnessFormat_iff f q H).2 ⟨Φ, h1, h2, h3⟩
    exact ⟨Φ', q, H, h, ⟨q, M⟩, rfl, ⟨hq, hM⟩, hP⟩

#print axioms Bridge3b.spec_memoryFormat_iff

/-- Memory formats refutable with certainty exist exactly for the hyperarithmetical functions. -/
theorem spec_memoryRefutable_iff (f : ℕ → ℕ) :
    HasMemoryRefutableWitnessFormat f ↔ Hyperarithmetical f := by
  rw [Bridge.spec_hyperarithmetical_iff, Interactive.memory_thm14_iff,
    HasMemoryRefutableWitnessFormat,
    spec_memoryFormat_iff f fun J H => MemoryQuestioningVerifiesWithCertainty J Hᶜ]
  simp only [MemoryQuestioningVerifiesWithCertainty, spec_memoryTranscript_eq, Set.mem_compl_iff]

#print axioms Bridge3b.spec_memoryRefutable_iff

/-- Memory formats verifiable in the limit exist exactly for the hyperarithmetical functions. -/
theorem spec_memoryLimit_iff (f : ℕ → ℕ) :
    HasMemoryLimitWitnessFormat f ↔ Hyperarithmetical f := by
  rw [Bridge.spec_hyperarithmetical_iff, Interactive.memory_thm14_iff_limit,
    HasMemoryLimitWitnessFormat, spec_memoryFormat_iff f MemoryQuestioningVerifiesInLimit]
  simp only [MemoryQuestioningVerifiesInLimit, spec_memoryTranscript_eq, ge_iff_le]

#print axioms Bridge3b.spec_memoryLimit_iff

/-- A computable function is computable from every oracle: the functional ignores the oracle. -/
theorem oracleComputable_of_computable {A B : Type} [Primcodable A] [Primcodable B]
    (x : NatBehaviour) {f : A → B} (hf : Computable f) : OracleComputableFrom x f :=
  ⟨⟨fun p => some (f p.2), Computable.option_some.comp (hf.comp Computable.snd),
    fun _ _ _ _ _ h => h⟩, fun _ => ⟨0, rfl⟩⟩

#print axioms Bridge3b.oracleComputable_of_computable

/-- H5 is refutable with certainty relative to every oracle. -/
theorem relNatRefutable_H5 (E : ArithmeticEnumeration) (x : NatBehaviour) :
    RelNatRefutableWithCertainty x (_root_.H5 E) := by
  obtain ⟨M, hM, h⟩ := Bridge2c.refutable E
  exact ⟨M, oracleComputable_of_computable x hM, h⟩

#print axioms Bridge3b.relNatRefutable_H5

end Bridge3b
