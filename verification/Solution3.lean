import Bridge3Oracle

/-!
# The specified statements on questioning, memory and oracles, proved

The statements are word for word those of `Challenge3.lean`; its definitions are copied in
`Bridge3.lean`. The proofs go through the bridges of `Bridge3Interactive.lean` and
`Bridge3Oracle.lean` to the theorems of the repository (`Interactive.lean`, `Oracle.lean`,
`OracleThm14.lean`, `Thm14Converse.lean`, `PaperSupplement.lean`).
-/

open MeasureTheory
open scoped ENNReal
open Describability Describability.Interactive Describability.Oracle
open Describability.CantorSpace hiding K

/-- “Certainty verification is unchanged by a questioning judge, for arbitrary
and for computable judges.” (Theorem 16, §B.16) -/
theorem spec_16_certainty {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningVerifiesWithCertainty J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesWithCertainty M H) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningVerifiesWithCertainty J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M H) := by
  rw [Bridge3.questioningCertainty_iff, Bridge3.passiveCertainty_iff,
    Bridge3.effQuestioningCertainty_iff, Bridge3.effPassiveCertainty_iff]
  exact ⟨intSurelyVerifiable_iff H, intEffSurelyVerifiable_iff H⟩

#print axioms spec_16_certainty

/-- “Limit verification is unchanged by a questioning judge, for arbitrary and
for computable judges.” (Theorem 16, §B.16) -/
theorem spec_16_limit {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningVerifiesInLimit J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesInLimit M H) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesInLimit M H) := by
  rw [Bridge3.questioningLimit_iff, Bridge3.passiveLimit_iff,
    Bridge3.effQuestioningLimit_iff, Bridge3.effPassiveLimit_iff]
  exact ⟨intLimitVerifiable_iff H, intEffLimitVerifiable_iff H⟩

#print axioms spec_16_limit

/-- “Refutability with certainty is unchanged by a questioning judge.”
(Theorem 16, §B.16) -/
theorem spec_16_refutable {A : Type} [Primcodable A] (H : Set (ℕ → A)) :
    ((∃ J : QuestioningJudge A, QuestioningRefutesWithCertainty J H) ↔
      ∃ M : List A → Bool, PassiveVerifiesWithCertainty M Hᶜ) ∧
    ((∃ J : QuestioningJudge A, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H) ↔
      ∃ M : List A → Bool, Computable M ∧ PassiveVerifiesWithCertainty M Hᶜ) := by
  exact spec_16_certainty Hᶜ

#print axioms spec_16_refutable

/-- “Theorem 1(a) and Theorem 1(b) also hold for questioning judges.”
(Theorem 16, §B.16) -/
theorem spec_16_thm1 :
    (∀ H : Set Behaviour, H.Nonempty →
      (∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J H) →
      ∃ ω, Computable ω ∧ ω ∈ H) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J K) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J Kᶜ) := by
  simp only [Bridge3.questioningCertainty_iff]
  refine ⟨fun H hne hH => ?_, int_thm1b⟩
  obtain ⟨ω, h1, h2⟩ := int_thm1a hH hne
  exact ⟨ω, h2, h1⟩

#print axioms spec_16_thm1

/-- “Theorem 2 also holds for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_thm2 :
    ¬ ∃ J : QuestioningJudge Bool,
      QuestioningVerifiesInLimit J {ω : Behaviour | ω ∉ K} := by
  rw [Bridge3.questioningLimit_iff]
  exact int_thm2

#print axioms spec_16_thm2

/-- “Theorem 9 also holds for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_thm9 (H : Set Behaviour) (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ∨
      (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H)) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  refine (int_thm9 (H := H) (htestable.imp (Bridge3.effQuestioningLimit_iff H).1
    (Bridge3.effQuestioningCertainty_iff Hᶜ).1) hne ?_).ge
  exact (Bridge.spec_excludes_iff H).1 hexcludes

#print axioms spec_16_thm9

/-- “Corollary 10 also holds for questioning judges.” (Theorem 16, §B.16) -/
theorem spec_16_cor10 (H : Set Behaviour) (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    (¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningVerifiesInLimit J H) ∧
    (¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
        QuestioningRefutesWithCertainty J H) := by
  exact ⟨fun h => absurd hsmall (not_lt.2 (spec_16_thm9 H hne hexcludes (Or.inl h))),
    fun h => absurd hsmall (not_lt.2 (spec_16_thm9 H hne hexcludes (Or.inr h)))⟩

#print axioms spec_16_cor10

/-- “The three witness-format characterizations transfer to questioning judges.”
(Theorem 14, §B.16) -/
theorem spec_16_thm14 (f : ℕ → ℕ) :
    (HasQuestioningRefutableWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningLimitWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasQuestioningSigma11WitnessFormat f ↔ Hyperarithmetical f) := by
  exact Bridge3.questioningFormats_iff f

#print axioms spec_16_thm14

/-- “For every respondent σ there is a non-computable σ′ that gives the same
transcript for the questions of q.” (Theorem 17(a), §B.17) -/
theorem spec_17a (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent Bool) :
    ∃ σ' : MemoryRespondent Bool, ¬ Computable σ' ∧
      ∀ n, memoryTranscript q σ' n = memoryTranscript q σ n := by
  simp only [Bridge3.memoryTranscript_eq]
  exact memory_invisible q σ

#print axioms spec_17a

/-- “No verdict based on the transcript singles out exactly the non-computable
respondents.” (Theorem 17(a), §B.17) -/
theorem spec_17a_verdict (q : List (ℕ × Bool) → ℕ) :
    (¬ ∃ M : List (ℕ × Bool) → Bool,
      ∀ σ : MemoryRespondent Bool,
        MemorySettlesYes M q σ ↔ ¬ Computable σ) ∧
    (¬ ∃ V : (ℕ → List (ℕ × Bool)) → Bool,
      ∀ σ : MemoryRespondent Bool,
        V (FullMemoryTranscript q σ) = true ↔ ¬ Computable σ) := by
  constructor
  · rintro ⟨M, h⟩
    simp only [MemorySettlesYes, Bridge3.memoryTranscript_eq] at h
    exact memory_global q (fun t => ∃ N, ∀ n, N ≤ n → M (t n) = true) h
  · rintro ⟨V, h⟩
    simp only [Bridge3.fullMemoryTranscript_eq] at h
    exact memory_global q (fun t => V t = true) h

#print axioms spec_17a_verdict

/-- “No single respondent can be singled out from the transcript.”
(Theorem 17(a), §B.17) -/
theorem spec_17a_single (q : List (ℕ × Bool) → ℕ)
    (σ₀ : MemoryRespondent Bool) :
    (¬ ∃ M : List (ℕ × Bool) → Bool,
      ∀ σ : MemoryRespondent Bool, MemorySettlesYes M q σ ↔ σ = σ₀) ∧
    (¬ ∃ V : (ℕ → List (ℕ × Bool)) → Bool,
      ∀ σ : MemoryRespondent Bool,
        V (FullMemoryTranscript q σ) = true ↔ σ = σ₀) := by
  constructor
  · rintro ⟨M, h⟩
    simp only [MemorySettlesYes, Bridge3.memoryTranscript_eq] at h
    exact memory_singleton q σ₀ (fun t => ∃ N, ∀ n, N ≤ n → M (t n) = true) h
  · rintro ⟨V, h⟩
    simp only [Bridge3.fullMemoryTranscript_eq] at h
    exact memory_singleton q σ₀ (fun t => V t = true) h

#print axioms spec_17a_single

/-- “There is no verdict that settles yes for no computable respondent but settles
yes for every respondent whose answer sequence is non-computable.”
(Theorem 17(b), §B.17) -/
theorem spec_17b (q : List (ℕ × Bool) → ℕ) :
    ¬ ∃ M : List (ℕ × Bool) → Bool,
      (∀ σ : MemoryRespondent Bool, Computable σ → ¬ MemorySettlesYes M q σ) ∧
      (∀ σ : MemoryRespondent Bool,
        ¬ Computable (memoryAnswerSequence q σ) → MemorySettlesYes M q σ) := by
  rintro ⟨M, h⟩
  simp only [MemorySettlesYes, Bridge3.memoryTranscript_eq, Bridge3.memoryAnswerSequence_eq] at h
  exact memory_thm2 q M h

#print axioms spec_17b

/-- “Theorem 2 also holds if the judge can restart the respondent and reach every
branch of the conversation tree.” (Theorem 17(c), §B.17) -/
theorem spec_17c :
    ¬ ∃ J : RestartingJudge,
      RestartVerifiesInLimit J {σ : MemoryRespondent Bool | ¬ Computable σ} := by
  rintro ⟨J, h⟩
  refine rewind_thm2 (fun t => Encodable.encode (J.query (Bridge3.recode t)))
    (fun t => J.verdict (Bridge3.recode t)) fun σ => ?_
  have := h σ
  simp only [Bridge3.restartTranscript_eq] at this
  exact this.symm

#print axioms spec_17c

/-- “If H is nonempty and a judge verifies it with certainty, then H has a
computable element.” (Paragraph after Theorem 17, §B.17, revised wording) -/
theorem spec_17_thm1a (H : Set (MemoryRespondent Bool)) (hne : H.Nonempty)
    (hverify : ∃ J : QuestioningJudge Bool, MemoryQuestioningVerifiesWithCertainty J H) :
    ∃ σ, σ ∈ H ∧ Computable σ := by
  obtain ⟨J, hJ⟩ := hverify
  simp only [MemoryQuestioningVerifiesWithCertainty, Bridge3.memoryTranscript_eq] at hJ
  exact memory_thm1a J.question J.verdict H hJ hne

#print axioms spec_17_thm1a

/-- “If H is nonempty, contains no computable respondent, and a computable judge
verifies it in the limit or refutes it with certainty, it receives continuum many
answer sequences from H.” (Paragraph after Theorem 17, §B.17, revised wording) -/
theorem spec_17_thm9 (J : QuestioningJudge Bool)
    (H : Set (MemoryRespondent Bool)) (hne : H.Nonempty)
    (hexcludes : ∀ σ, σ ∈ H → ¬ Computable σ)
    (hcomputable : ComputableQuestioningJudge J)
    (htestable : MemoryQuestioningVerifiesInLimit J H ∨
      MemoryQuestioningVerifiesWithCertainty J Hᶜ) :
    Cardinal.continuum ≤ Cardinal.mk (MemoryAnswerSequences J.question H) := by
  simp only [MemoryQuestioningVerifiesInLimit, MemoryQuestioningVerifiesWithCertainty,
    Bridge3.memoryTranscript_eq] at htestable
  rw [Bridge3.memoryAnswerSequences_eq]
  rcases htestable with h | h
  · exact (memory_thm9_limit hcomputable.1 hcomputable.2 h hne hexcludes).ge
  · exact (memory_thm9_refutable hcomputable.1 hcomputable.2 h hne hexcludes).ge

#print axioms spec_17_thm9

/-- “Every arbitrary test can be represented as an effective test relative to a
suitable oracle.” (Proposition 18(a), §B.18) -/
theorem spec_18a (H : Set Behaviour) :
    ((∃ M : Method, VerifiesWithCertainty M H) ↔
      ∃ x : NatBehaviour, RelVerifiesWithCertainty x H) ∧
    ((∃ M : Method, VerifiesInLimit M H) ↔
      ∃ x : NatBehaviour, RelVerifiesInLimit x H) ∧
    ((∃ M : Method, VerifiesWithCertainty M Hᶜ) ↔
      ∃ x : NatBehaviour, RelRefutesWithCertainty x H) := by
  simp only [Bridge3.relCertainty_iff, Bridge3.relLimit_iff, Bridge3.relRefutable_iff,
    Bridge.spec_verifiableWithCertainty_iff, Bridge.spec_verifiableInLimit_iff]
  exact ⟨surely_iff_exists_oracle H, limit_iff_exists_oracle H, refutable_iff_exists_oracle H⟩

#print axioms spec_18a

/-- “For every oracle x, non-computability relative to x cannot be verified in
the limit, even by a judge with oracle x.” (Proposition 18(b), §B.18) -/
theorem spec_18b :
    ∀ x : NatBehaviour,
      ¬ RelVerifiesInLimit x {ω : Behaviour | ¬ Computable ω} ∧
      ¬ ∃ M : Method, VerifiesInLimit M
        {ω : Behaviour | ¬ OracleComputableFrom x (fun n : ℕ => ω n)} := by
  intro x
  simp only [Bridge3.relLimit_iff, Bridge3.oracleComputableFrom_iff,
    Bridge.spec_verifiableInLimit_iff]
  exact ⟨thm2_every_oracle x, thm2_relativized x⟩

#print axioms spec_18b

/-- “A singleton {χ} is refutable with certainty or verifiable in the limit
relative to x exactly when χ is computable from x.” (Proposition 18(c), §B.18) -/
theorem spec_18c (x : NatBehaviour) (χ : Behaviour) :
    (RelRefutesWithCertainty x {χ} ∨ RelVerifiesInLimit x {χ}) ↔
      OracleComputableFrom x χ := by
  rw [Bridge3.relRefutable_iff, Bridge3.relLimit_iff, Bridge3.oracleComputableFrom_iff,
    singleton_limit_iff, singleton_refutable_iff, or_self]

#print axioms spec_18c

/-- “Theorem 9 holds relative to x for nonempty hypotheses containing no
x-computable sequence.” (Proposition 18(c), §B.18) -/
theorem spec_18c_thm9 (x : NatBehaviour) (H : Set Behaviour)
    (hne : H.Nonempty)
    (hnoX : ∀ ω, ω ∈ H → ¬ OracleComputableFrom x ω)
    (htestable : RelVerifiesInLimit x H ∨ RelRefutesWithCertainty x H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  simp only [Bridge3.oracleComputableFrom_iff] at hnoX
  rw [Bridge3.relRefutable_iff, Bridge3.relLimit_iff] at htestable
  rcases htestable with h | h
  · exact (thm9_rel_limit h hne hnoX).ge
  · exact (thm9_rel_refutable h hne hnoX).ge

#print axioms spec_18c_thm9

/-- “Witness formats relative to x exist with effective refutation or limit
verification exactly for functions hyperarithmetical in x.” (Proposition 18(d), §B.18) -/
theorem spec_18d (x : NatBehaviour) (f : ℕ → ℕ) :
    (HasRelRefutableWitnessFormat x f ↔ HyperarithmeticalIn x f) ∧
    (HasRelLimitWitnessFormat x f ↔ HyperarithmeticalIn x f) := by
  rw [Bridge3.relRefutableFormat_iff, Bridge3.relLimitFormat_iff, Bridge3.hyperarithmeticalIn_iff]
  exact ⟨Bridge3.rel_format_refutable_iff x f, Bridge3.rel_format_limit_iff x f⟩

#print axioms spec_18d

/-- “Every function is certifiable with a suitable oracle; this includes the
recognition of Kleene's notation system O.” (Proposition 18(d), §B.18) -/
theorem spec_18d_every :
    ∀ f : ℕ → ℕ, ∃ x : NatBehaviour,
      HasRelRefutableWitnessFormat x f ∧ HasRelLimitWitnessFormat x f := by
  intro f
  have hf : HyperarithmeticIn f f := hyperarithmeticIn_of_recFn (Hyper.recIn_self f)
  exact ⟨f, (Bridge3.relRefutableFormat_iff f f).2 ((Bridge3.rel_format_refutable_iff f f).2 hf),
    (Bridge3.relLimitFormat_iff f f).2 ((Bridge3.rel_format_limit_iff f f).2 hf)⟩

#print axioms spec_18d_every
