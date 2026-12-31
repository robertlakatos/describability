import Bridge3Oracle
import NegativeLemmas

/-!
# The definitions and hypotheses of `Challenge3.lean` say something

For every structure and every hypothesis that is a parameter of a statement of `Challenge3.lean`
there is an instance here, and for the definitions an example that has the property and one that
does not. The file uses the bridges and the theorems of the repository. The last lemmas are also
used by the refutations in `negative3/`.
-/

open Describability Describability.Interactive Describability.Oracle
open Describability.CantorSpace hiding K

namespace NonVacuity3

/-! ### Behaviours and hypotheses -/

/-- The behaviour that always says no. -/
def zero : Behaviour := fun _ => false

/-- A behaviour that is not computable from the oracle x. -/
theorem exists_not_from (x : NatBehaviour) : ∃ χ : Behaviour, ¬ OracleComputableFrom x χ := by
  obtain ⟨χ, -, h⟩ := MachineSide.exists_not_recFn x []
  exact ⟨χ, fun hc => h ((Bridge3.oracleComputableFrom_iff x χ).1 hc)⟩

#print axioms NonVacuity3.exists_not_from

/-- Computable functions are computable from every oracle. -/
theorem from_of_computable (x : NatBehaviour) {f : ℕ → Bool} (h : Computable f) :
    OracleComputableFrom x f := (Bridge3.oracleComputableFrom_iff x f).2 (RecFn.of_computable x h)

#print axioms NonVacuity3.from_of_computable

/-- Every behaviour is computable from some oracle. -/
theorem exists_from (χ : Behaviour) : ∃ x : NatBehaviour, OracleComputableFrom x χ :=
  (exists_oracle χ).imp fun x h => (Bridge3.oracleComputableFrom_iff x χ).2 h

#print axioms NonVacuity3.exists_from

/-- A behaviour that is not computable. -/
theorem exists_not_computable : ∃ χ : Behaviour, ¬ Computable χ :=
  (exists_not_from fun _ => 0).imp fun _ h hc => h (from_of_computable _ hc)

#print axioms NonVacuity3.exists_not_computable

/-- Computable from some oracle, not from another one. -/
theorem oracleComputableFrom_examples :
    ∃ (x y : NatBehaviour) (χ : Behaviour), OracleComputableFrom x χ ∧ ¬ OracleComputableFrom y χ := by
  obtain ⟨χ, h⟩ := exists_not_from fun _ => 0
  obtain ⟨x, hx⟩ := exists_from χ
  exact ⟨x, _, χ, hx, h⟩

#print axioms NonVacuity3.oracleComputableFrom_examples

/-- A singleton can be verified with certainty by no method. -/
theorem singleton_not_certain (χ : Behaviour) : ¬ SurelyVerifiableN ({χ} : Set Behaviour) := fun h =>
  not_countable_of_isOpen _ ((surelyVerifiable_iff_isOpen _).1 h) (Set.singleton_nonempty χ)
    (Set.countable_singleton χ)

#print axioms NonVacuity3.singleton_not_certain

/-- A singleton can be refuted with certainty by some questioning judge. -/
theorem singleton_refutable (χ : Behaviour) :
    ∃ J : QuestioningJudge Bool, QuestioningRefutesWithCertainty J {χ} := by
  obtain ⟨x, hx⟩ := exists_oracle χ
  exact (Bridge3.questioningCertainty_iff _).2 ((intSurelyVerifiable_iff _).2
    ((refutable_iff_exists_oracle _).2 ⟨x, (singleton_refutable_iff x χ).2 hx⟩))

#print axioms NonVacuity3.singleton_refutable

/-- “Always no” is refuted with certainty by a computable questioning judge. -/
theorem zero_eff_refutable : ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
    QuestioningRefutesWithCertainty J {zero} := by
  have h := Negative.refutable_zero
  rw [Bridge.spec_effectivelyRefutableWithCertainty_iff, Bridge.spec_KK_eq] at h
  exact (Bridge3.effQuestioningCertainty_iff _).2 ((intEffSurelyVerifiable_iff _).2 h)

#print axioms NonVacuity3.zero_eff_refutable

/-- A singleton has fewer elements than the continuum. -/
theorem mk_singleton_lt {γ : Type} (c : γ) : Cardinal.mk ({c} : Set γ) < Cardinal.continuum := by
  rw [Cardinal.mk_singleton]; exact_mod_cast Cardinal.nat_lt_continuum 1

#print axioms NonVacuity3.mk_singleton_lt

/-- K is verified in the limit by some questioning judge, but by no computable one. -/
theorem K_limit : (∃ J : QuestioningJudge Bool, QuestioningVerifiesInLimit J K) ∧
    ¬ ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧ QuestioningVerifiesInLimit J K := by
  rw [Bridge3.questioningLimit_iff, Bridge3.effQuestioningLimit_iff, intLimitVerifiable_iff,
    intEffLimitVerifiable_iff]
  exact ⟨MachineSide.K_limitVerifiable, MachineSide.K_not_effLimitVerifiable⟩

#print axioms NonVacuity3.K_limit

/-- The hypotheses of `spec_16_thm9` can be satisfied, in both forms: a non-empty hypothesis without
computable elements that a computable questioning judge verifies in the limit and refutes with
certainty (H4 of Proposition 12). -/
theorem hyp_spec_16_thm9 : ∃ H : Set Behaviour, H.Nonempty ∧ (∀ ω, ω ∈ H → ¬ Computable ω) ∧
    (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧ QuestioningVerifiesInLimit J H) ∧
    ∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J ∧
      QuestioningRefutesWithCertainty J H :=
  ⟨Describability.H4, H4_nonempty, H4_excludes,
    (Bridge3.effQuestioningLimit_iff _).2 ((intEffLimitVerifiable_iff _).2 prop12_H4.2.2.2),
    (Bridge3.effQuestioningCertainty_iff _).2 ((intEffSurelyVerifiable_iff _).2 prop12_H4.2.1)⟩

#print axioms NonVacuity3.hyp_spec_16_thm9

/-- The hypotheses of `spec_16_cor10` can be satisfied. -/
theorem hyp_spec_16_cor10 : ∃ H : Set Behaviour, H.Nonempty ∧ (∀ ω, ω ∈ H → ¬ Computable ω) ∧
    Cardinal.mk H < Cardinal.continuum := by
  obtain ⟨χ, h⟩ := exists_not_computable
  exact ⟨{χ}, Set.singleton_nonempty χ, fun _ hω => Set.mem_singleton_iff.1 hω ▸ h, mk_singleton_lt χ⟩

#print axioms NonVacuity3.hyp_spec_16_cor10

/-! ### Questioning judges and transcripts -/

/-- A transcript without memory: the judge asks 0, 1, 2, …. -/
theorem questioningTranscript_example :
    questioningTranscript List.length (fun n => n * n) 3 = [(0, 0), (1, 1), (2, 4)] := by decide

#print axioms NonVacuity3.questioningTranscript_example

/-- A judge whose next question is the last answer plus one: the rule really adapts. -/
theorem questioningTranscript_adaptive :
    questioningTranscript (fun h => (h.getLastD (0, 0)).2 + 1) (fun n => n * n) 3 =
      [(1, 1), (2, 4), (5, 25)] := by decide

#print axioms NonVacuity3.questioningTranscript_adaptive

/-- A transcript with memory: the respondent answers with the sum of all questions so far, the
current one included. -/
theorem memoryTranscript_example :
    memoryTranscript (fun _ => 2) (fun l => l.sum) 3 = [(2, 2), (2, 4), (2, 6)] := by decide

#print axioms NonVacuity3.memoryTranscript_example

/-- The answers of the same respondent; two equal questions get different answers. -/
theorem memoryAnswerSequence_example :
    memoryAnswerSequence (fun _ => 2) (fun l => l.sum) 0 = 2 ∧
      memoryAnswerSequence (fun _ => 2) (fun l => l.sum) 1 = 4 := by decide

#print axioms NonVacuity3.memoryAnswerSequence_example

/-- A restarted conversation. -/
theorem restartTranscript_example :
    restartTranscript ⟨fun h => List.range h.length, fun _ => true⟩ (fun l => l.length == 1) 3 =
      [([], false), ([0], true), ([0, 1], false)] := by decide

#print axioms NonVacuity3.restartTranscript_example

/-- An initial segment of a conversation. -/
theorem memoryConversationPrefix_example :
    memoryConversationPrefix (fun n => (n, true)) 2 = [(0, true), (1, true)] := by decide

#print axioms NonVacuity3.memoryConversationPrefix_example

/-- A computable questioning judge and one that is not computable. -/
theorem computableQuestioningJudge_examples :
    (∃ J : QuestioningJudge Bool, ComputableQuestioningJudge J) ∧
      ∃ J : QuestioningJudge Bool, ¬ ComputableQuestioningJudge J := by
  obtain ⟨χ, h⟩ := exists_not_computable
  refine ⟨⟨⟨fun _ => 0, fun _ => true⟩, Computable.const _, Computable.const _⟩,
    ⟨fun _ => 0, fun l => χ l.length⟩, fun hc => h ?_⟩
  have hl : Primrec fun n : ℕ => (List.range n).map fun _ => ((0, false) : ℕ × Bool) :=
    Primrec.list_map Primrec.list_range (Primrec.const (0, false)).to₂
  exact (hc.2.comp hl.to_comp).of_eq fun n => by simp

#print axioms NonVacuity3.computableQuestioningJudge_examples

/-- Eventually yes, and not eventually yes though yes infinitely often. -/
theorem eventuallyYesOn_examples (ω : ℕ → Bool) : EventuallyYesOn (fun l => 3 ≤ l.length) ω ∧
    ¬ EventuallyYesOn (fun l => l.length % 2 = 0) ω := by
  refine ⟨⟨3, fun n hn => by simpa using hn⟩, fun ⟨N, h⟩ => ?_⟩
  have h1 := h N le_rfl
  have h2 := h (N + 1) (by omega)
  simp only [List.length_map, List.length_range, decide_eq_true_eq] at h1 h2
  omega

#print axioms NonVacuity3.eventuallyYesOn_examples

/-- With certainty: everything can be verified, K cannot, neither by watching nor by asking. -/
theorem certainty_examples :
    (∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J Set.univ) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesWithCertainty J K) ∧
    (∃ M : List Bool → Bool, PassiveVerifiesWithCertainty M Set.univ) ∧
    ¬ ∃ M : List Bool → Bool, PassiveVerifiesWithCertainty M K :=
  ⟨⟨⟨fun _ => 0, fun _ => true⟩, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩⟩,
    fun h => int_thm1b.1 ((Bridge3.questioningCertainty_iff _).1 h),
    ⟨fun _ => true, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩⟩,
    fun h => thm1b.1 ((Bridge3.passiveCertainty_iff _).1 h)⟩

#print axioms NonVacuity3.certainty_examples

/-- In the limit: K can be verified, its complement cannot. -/
theorem limit_examples :
    (∃ J : QuestioningJudge Bool, QuestioningVerifiesInLimit J K) ∧
    (¬ ∃ J : QuestioningJudge Bool, QuestioningVerifiesInLimit J Kᶜ) ∧
    (∃ M : List Bool → Bool, PassiveVerifiesInLimit M K) ∧
    ¬ ∃ M : List Bool → Bool, PassiveVerifiesInLimit M Kᶜ :=
  ⟨K_limit.1, fun h => int_thm2 ((Bridge3.questioningLimit_iff _).1 h),
    (Bridge3.passiveLimit_iff _).2 MachineSide.K_limitVerifiable,
    fun h => int_thm2 ((intLimitVerifiable_iff _).2 ((Bridge3.passiveLimit_iff _).1 h))⟩

#print axioms NonVacuity3.limit_examples

/-- Refutation: “always no” can be refuted with certainty, its complement cannot. -/
theorem refutes_examples :
    (∃ J : QuestioningJudge Bool, QuestioningRefutesWithCertainty J {zero}) ∧
      ¬ ∃ J : QuestioningJudge Bool, QuestioningRefutesWithCertainty J ({zero}ᶜ : Set Behaviour) := by
  refine ⟨singleton_refutable zero, fun ⟨J, h⟩ => singleton_not_certain zero ?_⟩
  rw [QuestioningRefutesWithCertainty, compl_compl] at h
  exact (intSurelyVerifiable_iff _).1 ((Bridge3.questioningCertainty_iff _).1 ⟨J, h⟩)

#print axioms NonVacuity3.refutes_examples

/-! ### Witness formats -/

/-- Each of the three kinds of formats exists for some function and not for some other. -/
theorem questioningFormats_examples :
    ((∃ f, HasQuestioningRefutableWitnessFormat f) ∧ ∃ f, ¬ HasQuestioningRefutableWitnessFormat f) ∧
    ((∃ f, HasQuestioningLimitWitnessFormat f) ∧ ∃ f, ¬ HasQuestioningLimitWitnessFormat f) ∧
    (∃ f, HasQuestioningSigma11WitnessFormat f) ∧ ∃ f, ¬ HasQuestioningSigma11WitnessFormat f := by
  have h0 : Hyperarithmetical fun _ => 0 := (Bridge.spec_hyperarithmetical_iff _).2
    ((hyperarithmeticIn_computable (Computable.const 0) _).1
      (hyperarithmeticIn_of_recFn (RecFn.of_computable (fun _ => 0) (Computable.const 0))))
  obtain ⟨f, hf⟩ := Negative.exists_not_hyp
  have a := Bridge3.questioningFormats_iff fun _ => 0
  have b := Bridge3.questioningFormats_iff f
  exact ⟨⟨⟨_, a.1.2 h0⟩, f, fun h => hf (b.1.1 h)⟩, ⟨⟨_, a.2.1.2 h0⟩, f, fun h => hf (b.2.1.1 h)⟩,
    ⟨_, a.2.2.2 h0⟩, f, fun h => hf (b.2.2.1 h)⟩

#print axioms NonVacuity3.questioningFormats_examples

/-- The functional that always outputs 0. -/
def zeroFunctional : TuringFunctional := ⟨fun _ => some 0, Computable.const _, fun _ _ _ _ _ h => h⟩

/-- A witness format for respondents with memory, and a function for which this one is none. -/
theorem memoryIsWitnessFormat_examples (q : List (ℕ × ℕ) → ℕ) :
    MemoryIsWitnessFormat (fun _ => 0) zeroFunctional q Set.univ ∧
      ¬ MemoryIsWitnessFormat (fun _ => 1) zeroFunctional q Set.univ := by
  refine ⟨⟨⟨fun _ => 0, trivial⟩, fun _ _ _ => ⟨0, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨_, hk⟩ := h.2 (fun _ => 0) trivial 0
  simp [zeroFunctional] at hk

#print axioms NonVacuity3.memoryIsWitnessFormat_examples

/-- A function that is not hyperarithmetical has no format with memory. -/
theorem memoryFormats_hyp (f : ℕ → ℕ)
    (h : HasMemoryRefutableWitnessFormat f ∨ HasMemoryLimitWitnessFormat f) : Hyperarithmetical f := by
  rw [Bridge.spec_hyperarithmetical_iff]
  rcases h with ⟨Φ, q, H, ⟨hne, hv⟩, J, rfl, ⟨h1, h2⟩, h⟩ | ⟨Φ, q, H, ⟨hne, hv⟩, J, rfl, ⟨h1, h2⟩, h⟩
  · simp only [MemoryQuestioningVerifiesWithCertainty, Bridge3.memoryTranscript_eq] at h
    exact memory_thm14_iff.2 ⟨J.question, J.verdict, fun l n => Φ.run (l, n), H, h1, h2,
      Φ.computable_run, hne, h, fun σ hσ n => by
        rw [← Bridge3.memoryAnswerSequence_eq]; exact (Bridge.spec_outputs_iff Φ _ n _).1 (hv σ hσ n)⟩
  · simp only [MemoryQuestioningVerifiesInLimit, Bridge3.memoryTranscript_eq] at h
    exact memory_thm14_iff_limit.2 ⟨J.question, J.verdict, fun l n => Φ.run (l, n), H, h1, h2,
      Φ.computable_run, hne, h, fun σ hσ n => by
        rw [← Bridge3.memoryAnswerSequence_eq]; exact (Bridge.spec_outputs_iff Φ _ n _).1 (hv σ hσ n)⟩

#print axioms NonVacuity3.memoryFormats_hyp

/-- The two kinds of formats with memory exist for some function and not for some other. -/
theorem memoryFormats_examples :
    ((∃ f, HasMemoryRefutableWitnessFormat f) ∧ ∃ f, ¬ HasMemoryRefutableWitnessFormat f) ∧
    (∃ f, HasMemoryLimitWitnessFormat f) ∧ ∃ f, ¬ HasMemoryLimitWitnessFormat f := by
  obtain ⟨f, hf⟩ := Negative.exists_not_hyp
  refine ⟨⟨⟨fun _ => 0, zeroFunctional, fun _ => 0, Set.univ, (memoryIsWitnessFormat_examples _).1,
      ⟨fun _ => 0, fun _ => false⟩, rfl, ⟨Computable.const _, Computable.const _⟩, fun σ => by simp⟩,
      f, fun h => hf (memoryFormats_hyp f (.inl h))⟩,
    ⟨fun _ => 0, zeroFunctional, fun _ => 0, Set.univ, (memoryIsWitnessFormat_examples _).1,
      ⟨fun _ => 0, fun _ => true⟩, rfl, ⟨Computable.const _, Computable.const _⟩, fun σ => by simp⟩,
      f, fun h => hf (memoryFormats_hyp f (.inr h))⟩

#print axioms NonVacuity3.memoryFormats_examples

/-! ### Respondents with memory -/

/-- A judge settles on yes or not. -/
theorem memorySettlesYes_examples (q : List (ℕ × Bool) → ℕ) (σ : MemoryRespondent Bool) :
    MemorySettlesYes (fun _ => true) q σ ∧ ¬ MemorySettlesYes (fun _ => false) q σ :=
  ⟨⟨0, fun _ _ => rfl⟩, fun ⟨N, h⟩ => Bool.noConfusion (h N le_rfl)⟩

#print axioms NonVacuity3.memorySettlesYes_examples

/-- With certainty and in the limit, everything can be verified by a judge that always says yes, and
nothing by that judge except everything. -/
theorem memoryVerifies_examples (q : List (ℕ × Bool) → ℕ) :
    MemoryQuestioningVerifiesWithCertainty ⟨q, fun _ => true⟩ Set.univ ∧
    ¬ MemoryQuestioningVerifiesWithCertainty ⟨q, fun _ => true⟩ ∅ ∧
    MemoryQuestioningVerifiesInLimit ⟨q, fun _ => true⟩ Set.univ ∧
    ¬ MemoryQuestioningVerifiesInLimit ⟨q, fun _ => true⟩ ∅ :=
  ⟨fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩, fun h => (h fun _ => true).2 ⟨0, rfl⟩,
    fun _ => ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun _ => trivial⟩,
    fun h => (h fun _ => true).2 ⟨0, fun _ _ => rfl⟩⟩

#print axioms NonVacuity3.memoryVerifies_examples

/-- A restarting judge verifies everything in the limit; the same judge does not verify ∅. -/
theorem restartVerifies_examples :
    RestartVerifiesInLimit ⟨fun _ => [], fun _ => true⟩ Set.univ ∧
      ¬ RestartVerifiesInLimit ⟨fun _ => [], fun _ => true⟩ ∅ :=
  ⟨fun _ => ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun _ => trivial⟩,
    fun h => (h fun _ => true).2 ⟨0, fun _ _ => rfl⟩⟩

#print axioms NonVacuity3.restartVerifies_examples

/-- The hypotheses of `spec_17_thm1a` can be satisfied by an H that is not everything: “the first
answer is yes”. -/
theorem hyp_spec_17_thm1a : ∃ H : Set (MemoryRespondent Bool), H.Nonempty ∧ H ≠ Set.univ ∧
    ∃ J : QuestioningJudge Bool, MemoryQuestioningVerifiesWithCertainty J H := by
  refine ⟨{σ | σ [0] = true}, ⟨fun _ => true, rfl⟩, fun h => ?_,
    ⟨fun _ => 0, fun t => (t.map Prod.snd).head? == some true⟩, fun σ => ⟨fun h => ⟨1, ?_⟩, ?_⟩⟩
  · have := h.symm ▸ Set.mem_univ (fun _ : List ℕ => false)
    exact Bool.noConfusion this
  · simpa [memoryTranscript] using h
  · rintro ⟨n, hn⟩
    simp only [Bridge3.memoryTranscript_eq, map_snd_runM] at hn
    cases n with
    | zero => simp [prefN] at hn
    | succ n => simpa [prefN, List.ofFn_succ, answers, runM] using hn

#print axioms NonVacuity3.hyp_spec_17_thm1a

/-- The answers of a computable respondent to a computable rule are computable. -/
theorem computable_answers {q : List (ℕ × Bool) → ℕ} (hq : Computable q)
    {σ : MemoryRespondent Bool} (hσ : Computable σ) : Computable (memoryAnswerSequence q σ) := by
  rw [Bridge3.memoryAnswerSequence_eq]
  have hqs : Computable fun t : List (ℕ × Bool) => t.map Prod.fst ++ [q t] :=
    Primrec.list_concat.to_comp.comp
      (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp hq
  have hs : Computable₂ fun (_ : ℕ) (r : ℕ × List (ℕ × Bool)) =>
      r.2 ++ [(q r.2, σ (r.2.map Prod.fst ++ [q r.2]))] := by
    have ht : Computable fun p : ℕ × ℕ × List (ℕ × Bool) => p.2.2 :=
      Computable.snd.comp Computable.snd
    exact Primrec.list_concat.to_comp.comp ht
      (Computable.pair (hq.comp ht) (hσ.comp (hqs.comp ht)))
  have hrun : Computable (runM q σ) :=
    (Computable.nat_rec Computable.id (Computable.const []) hs).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [id] at ih ⊢; rw [ih]; rfl
  exact hσ.comp (hqs.comp hrun)

#print axioms NonVacuity3.computable_answers

/-- For every sequence of answers there is a respondent that gives it, whatever is asked. -/
theorem exists_respondent (q : List (ℕ × Bool) → ℕ) (a : Behaviour) :
    ∃ σ : MemoryRespondent Bool, memoryAnswerSequence q σ = a :=
  ⟨recite a, by rw [Bridge3.memoryAnswerSequence_eq, answers_recite]⟩

#print axioms NonVacuity3.exists_respondent

/-- The answer sequences received from everybody are all sequences; from nobody, none. -/
theorem memoryAnswerSequences_examples (q : List (ℕ × Bool) → ℕ) :
    MemoryAnswerSequences q Set.univ = Set.univ ∧ MemoryAnswerSequences q ∅ = ∅ :=
  ⟨Set.eq_univ_of_forall fun a => (exists_respondent q a).imp fun _ h => ⟨trivial, h⟩,
    Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h⟩

#print axioms NonVacuity3.memoryAnswerSequences_examples

/-- The judge that asks 0, 1, 2, … and looks at the answers only. -/
def listener (M : Method) : QuestioningJudge Bool := ⟨List.length, fun t => M (t.map Prod.snd)⟩

/-- What the listener sees are the initial segments of the answer sequence. -/
theorem listener_sees (M : Method) (σ : MemoryRespondent Bool) (n : ℕ) :
    (listener M).verdict (memoryTranscript (listener M).question σ n) =
      M (prefN (memoryAnswerSequence List.length σ) n) := by
  simp only [listener, Bridge3.memoryTranscript_eq, map_snd_runM, Bridge3.memoryAnswerSequence_eq]

#print axioms NonVacuity3.listener_sees

/-- The hypotheses of `spec_17_thm9` can be satisfied: the respondents whose answers to 0, 1, 2, …
are an element of H4. -/
theorem hyp_spec_17_thm9 : ∃ (J : QuestioningJudge Bool) (H : Set (MemoryRespondent Bool)),
    H.Nonempty ∧ (∀ σ, σ ∈ H → ¬ Computable σ) ∧ ComputableQuestioningJudge J ∧
      MemoryQuestioningVerifiesWithCertainty J Hᶜ := by
  obtain ⟨M, hM, h⟩ := prop12_H4.2.1
  refine ⟨listener M, {σ | memoryAnswerSequence List.length σ ∈ Describability.H4}, ?_,
    fun σ hσ hc => H4_excludes _ hσ (computable_answers Computable.list_length hc),
    ⟨Computable.list_length, hM.comp computable_map_snd⟩, fun σ => ?_⟩
  · obtain ⟨a, ha⟩ := H4_nonempty
    obtain ⟨σ, rfl⟩ := exists_respondent List.length a
    exact ⟨σ, ha⟩
  · simp only [listener_sees]
    exact h _

#print axioms NonVacuity3.hyp_spec_17_thm9

/-! ### Oracle judges -/

/-- An oracle functional exists: read the oracle at the given place. -/
theorem oracleTuringFunctional_nonempty : ∃ Φ : OracleTuringFunctional ℕ ℕ,
    ∀ (x : NatBehaviour) a, ∃ k, Φ.run (natPrefix x k, a) = some (x a) := by
  refine ⟨⟨fun p => p.1[p.2]?, Primrec.list_getElem?.to_comp, ?_⟩, fun x a => ⟨a + 1, ?_⟩⟩
  · rintro s _ a b ⟨u, rfl⟩ h
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1 ▸ h
  · simp [natPrefix]

#print axioms NonVacuity3.oracleTuringFunctional_nonempty

/-- Verification with certainty, in the limit and refutation relative to x. -/
theorem relative_examples (x : NatBehaviour) :
    RelVerifiesWithCertainty x Set.univ ∧ ¬ RelVerifiesWithCertainty x K ∧
    RelVerifiesInLimit x Set.univ ∧ ¬ RelVerifiesInLimit x Kᶜ ∧
    RelRefutesWithCertainty x {zero} ∧ ¬ RelRefutesWithCertainty x K := by
  have hy : OracleComputableFrom x fun _ : List Bool => true :=
    (Bridge3.oracleComputableFrom_iff _ _).2 (RecFn.of_computable x (Computable.const true))
  refine ⟨⟨fun _ => true, hy, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩⟩, ?_,
    ⟨fun _ => true, hy, fun _ => ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun _ => trivial⟩⟩, ?_, ?_, ?_⟩
  · exact fun h => thm1b.1 ((surely_iff_exists_oracle _).2 ⟨x, (Bridge3.relCertainty_iff _ _).1 h⟩)
  · exact fun h => thm2_every_oracle x ((Bridge3.relLimit_iff _ _).1 h)
  · exact (Bridge3.relRefutable_iff _ _).2 ((singleton_refutable_iff x zero).2
      (RecFn.of_computable x (Computable.const false)))
  · exact fun h => thm1b.2 ((surely_iff_exists_oracle _).2 ⟨x, (Bridge3.relCertainty_iff _ _).1 h⟩)

#print axioms NonVacuity3.relative_examples

/-- The hypotheses of `spec_18c_thm9` can be satisfied (with a computable oracle, by H4). -/
theorem hyp_spec_18c_thm9 : ∃ (x : NatBehaviour) (H : Set Behaviour), H.Nonempty ∧
    (∀ ω, ω ∈ H → ¬ OracleComputableFrom x ω) ∧ RelRefutesWithCertainty x H :=
  ⟨fun _ => 0, Describability.H4, H4_nonempty, fun ω hω h => H4_excludes ω hω
    (RecFn.computable (Computable.const 0) ((Bridge3.oracleComputableFrom_iff _ _).1 h)),
    (Bridge3.relRefutable_iff _ _).2 (refutableRel_of_eff _ prop12_H4.2.1)⟩

#print axioms NonVacuity3.hyp_spec_18c_thm9

/-- There are only countably many computable functions on the numbers, hence only countably many
functions are hyperarithmetical in a given x. -/
theorem countable_hypIn (x : NatBehaviour) : {f | HyperarithmeticalIn x f}.Countable := by
  let P := (ℕ × ℕ) × List ℕ × List ℕ
  let F : {g : ℕ → ℕ // Computable g} → Set (ℕ → ℕ) := fun g =>
    {f | ∀ n v, f n = v ↔ ∃ z : ℕ → ℕ, ∀ k,
      g.val (Encodable.encode (((n, v), prefN x k, prefN z k) : P)) = 1}
  have : Countable {g : ℕ → ℕ // Computable g} := inferInstance
  refine (Set.countable_iUnion (t := F) fun g => ?_).mono fun f hf => ?_
  · refine Set.Subsingleton.countable fun f hf f' hf' => funext fun n => ?_
    exact ((hf' n (f n)).2 ((hf n (f n)).1 rfl)).symm
  · obtain ⟨⟨B, hB, h⟩, -⟩ := (Bridge3.hyperarithmeticalIn_iff x f).1 hf
    let g : ℕ → ℕ := fun c => (Encodable.decode (α := P) c).elim 0
      fun p => (B p.1 p.2.1 p.2.2).toNat
    have hg : Computable g := by
      have h1 : Computable₂ fun (_ : ℕ) (p : P) => (B p.1 p.2.1 p.2.2).toNat :=
        (Primrec.dom_bool _).to_comp.comp (hB.comp Computable.snd)
      refine (Computable.option_casesOn Computable.decode (Computable.const 0) h1).of_eq fun c => ?_
      simp only [g]
      cases Encodable.decode (α := P) c <;> rfl
    refine Set.mem_iUnion.2 ⟨⟨g, hg⟩, fun n v => (h (n, v)).trans ?_⟩
    refine exists_congr fun z => forall_congr' fun k => ?_
    simp only [g, Encodable.encodek, Option.elim_some]
    cases B (n, v) (prefN x k) (prefN z k) <;> simp

#print axioms NonVacuity3.countable_hypIn

/-- Some function is not hyperarithmetical in x. -/
theorem exists_not_hypIn (x : NatBehaviour) : ∃ f, ¬ HyperarithmeticalIn x f := by
  by_contra h
  push Not at h
  have hinj : Function.Injective fun (ω : Behaviour) (n : ℕ) => (ω n).toNat := fun ω ω' h =>
    funext fun n => by
      have := congrFun h n
      cases h1 : ω n <;> cases h2 : ω' n <;> simp_all
  refine not_countable_of_isOpen (Set.univ : Set Cantor) isOpen_univ Set.univ_nonempty ?_
  exact ((countable_hypIn x).preimage hinj).mono fun ω _ => by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact h _

#print axioms NonVacuity3.exists_not_hypIn

/-- Every function is hyperarithmetical in itself. -/
theorem hypIn_self (f : ℕ → ℕ) : HyperarithmeticalIn f f :=
  (Bridge3.hyperarithmeticalIn_iff f f).2 (hyperarithmeticIn_of_recFn (Hyper.recIn_self f))

#print axioms NonVacuity3.hypIn_self

/-- For every x: Σ¹₁ in x and hyperarithmetical in x hold for some and fail for others, and so do
the two kinds of formats relative to x. -/
theorem relative_formats_examples (x : NatBehaviour) :
    ((∃ A : Set (ℕ × ℕ), Sigma11RelDefinable x A) ∧ ∃ A : Set (ℕ × ℕ), ¬ Sigma11RelDefinable x A) ∧
    ((∃ f, HyperarithmeticalIn x f) ∧ ∃ f, ¬ HyperarithmeticalIn x f) ∧
    ((∃ f, HasRelRefutableWitnessFormat x f) ∧ ∃ f, ¬ HasRelRefutableWitnessFormat x f) ∧
    (∃ f, HasRelLimitWitnessFormat x f) ∧ ∃ f, ¬ HasRelLimitWitnessFormat x f := by
  obtain ⟨f, hf⟩ := exists_not_hypIn x
  have hx := hypIn_self x
  have ex := (Bridge3.hyperarithmeticalIn_iff x x).1 hx
  refine ⟨⟨⟨_, hx.1⟩, ?_⟩, ⟨⟨x, hx⟩, f, hf⟩,
    ⟨⟨x, (Bridge3.relRefutableFormat_iff x x).2 ((Bridge3.rel_format_refutable_iff x x).2 ex)⟩, f,
      fun h => hf ((Bridge3.hyperarithmeticalIn_iff x f).2
        ((Bridge3.rel_format_refutable_iff x f).1 ((Bridge3.relRefutableFormat_iff x f).1 h)))⟩,
    ⟨x, (Bridge3.relLimitFormat_iff x x).2 ((Bridge3.rel_format_limit_iff x x).2 ex)⟩, f,
      fun h => hf ((Bridge3.hyperarithmeticalIn_iff x f).2
        ((Bridge3.rel_format_limit_iff x f).1 ((Bridge3.relLimitFormat_iff x f).1 h)))⟩
  by_contra h
  push Not at h
  exact hf ⟨h _, h _⟩

#print axioms NonVacuity3.relative_formats_examples

end NonVacuity3
