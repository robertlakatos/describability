import Bridge4bTruth
import NonVacuity2

/-!
# The definitions and hypotheses of `Challenge4b.lean` say something

For every structure and every hypothesis that is a parameter of a statement of `Challenge4b.lean`
there is an instance here (the fair coin is `Negative.fair`, the enumeration of the sentences is
`NonVacuity2.arithmeticEnumeration_nonempty`), and for every definition an example that has the property
and one that does not. The two notions of a randomized witness format occur only in `spec_21d`; that they hold
exactly for the hyperarithmetical functions is proved here, so the third part of that false statement is true.
-/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor pref coin half)
open Describability.RandomJudge

namespace NonVacuity4b

/-! ## Judges for yes–no answers -/

/-- The toss of a coin verifies everything with reliability 1/2 and K not with reliability 1. -/
theorem verifiesWithReliability_examples :
    VerifiesWithReliability (coin half) SingleCoinTossJudge K (1 / 2) ∧
      ¬ VerifiesWithReliability (coin half) SingleCoinTossJudge K 1 := by
  refine ⟨⟨fun ω _ => (Bridge4b.singleCoinToss_prob ω).ge, fun ω _ => ?_⟩, fun h => ?_⟩
  · rw [Bridge4b.singleCoinToss_prob]; norm_num
  · have := h.1 (fun _ => true) (Computable.const true)
    rw [Bridge4b.singleCoinToss_prob] at this
    norm_num at this

#print axioms NonVacuity4b.verifiesWithReliability_examples

/-- A set of behaviours that is not an event. -/
theorem exists_not_measurable : ∃ A : Set Behaviour, ¬ MeasurableSet A := by
  obtain ⟨M, hM⟩ := settles_not_measurable (α := Bool)
  exact ⟨_, hM fun _ => true⟩

#print axioms NonVacuity4b.exists_not_measurable

/-- A countable intersection of hypotheses verifiable in the limit is an event. -/
theorem measurable_of_intersection {H : Set Behaviour}
    (h : IsCountableIntersectionOfLimitVerifiable H) : MeasurableSet H := by
  obtain ⟨A, hA, hH⟩ := h
  have : H = ⋂ n, A n := Set.ext fun ω => by rw [hH, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iInter fun n => ?_
  obtain ⟨M, hM⟩ := hA n
  have : A n = ⋃ s, ⋂ t, ⋂ (_ : s ≤ t), {ω : Cantor | M (pref ω t) = true} := by
    ext ω
    rw [(Bridge.spec_verifiesInLimit_iff M _).1 hM ω]
    simp
  rw [this]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    (CantorSpace.isOpen_pref t fun l => M l = true).measurableSet

#print axioms NonVacuity4b.measurable_of_intersection

/-- ¬K is a countable intersection of hypotheses verifiable in the limit; some set is not. -/
theorem countableIntersection_examples :
    IsCountableIntersectionOfLimitVerifiable Kᶜ ∧
      ∃ A, ¬ IsCountableIntersectionOfLimitVerifiable A := by
  refine ⟨(Bridge4b.spec_countableIntersection_iff _).2 ((almostSure_iff _).1 ?_), ?_⟩
  · obtain ⟨M, hM, h⟩ := almostSure_notK
    exact ⟨M, hM.measurable, h⟩
  · obtain ⟨A, hA⟩ := exists_not_measurable
    exact ⟨A, fun h => hA (measurable_of_intersection h)⟩

#print axioms NonVacuity4b.countableIntersection_examples

/-- ¬K has a verifier with probability one; some set has none. -/
theorem probabilityOneVerifier_examples :
    HasProbabilityOneRandomizedVerifier (coin half) Kᶜ ∧
      ∃ A, ¬ HasProbabilityOneRandomizedVerifier (coin half) A := by
  have h : ∀ H, HasProbabilityOneRandomizedVerifier (coin half) H ↔
      IsCountableIntersectionOfLimitVerifiable H := fun H => (Bridge4b.spec_almostSure_iff H).trans
    ((almostSure_iff H).trans (Bridge4b.spec_countableIntersection_iff H).symm)
  simp only [h]
  exact countableIntersection_examples

#print axioms NonVacuity4b.probabilityOneVerifier_examples

/-- The coin-toss judge says yes for some tosses and no for others. -/
theorem singleCoinTossJudge_examples :
    SingleCoinTossJudge.verdict [] (fun _ => true) = true ∧
      SingleCoinTossJudge.verdict [] (fun _ => false) = false := ⟨rfl, rfl⟩

#print axioms NonVacuity4b.singleCoinTossJudge_examples

/-! ## Judges for natural-number answers -/

/-- The judge that ignores its coins and gives the verdicts of a method. -/
def natJudge (M : NatMethod) : NatRandomizedMethod where
  verdict s _ := M s
  verdict_event _ _ := MeasurableSet.const _

/-- There is a randomized judge for natural-number answers. -/
theorem natRandomizedMethod_nonempty : Nonempty NatRandomizedMethod := ⟨natJudge fun _ => true⟩

#print axioms NonVacuity4b.natRandomizedMethod_nonempty

/-- Settling on yes for all coin tosses, and for none. -/
theorem natSettledYesEvent_examples (y : NatBehaviour) :
    NatSettledYesEvent (natJudge fun _ => true) y = Set.univ ∧
      NatSettledYesEvent (natJudge fun _ => false) y = ∅ :=
  ⟨Set.eq_univ_of_forall fun _ => ⟨0, fun _ _ => rfl⟩,
    Set.eq_empty_of_forall_notMem fun _ ⟨N, h⟩ => Bool.noConfusion (h N le_rfl)⟩

#print axioms NonVacuity4b.natSettledYesEvent_examples

/-- Probability 1 and probability 0. -/
theorem natProbabilityOfYes_examples (y : NatBehaviour) :
    NatProbabilityOfYes (coin half) (natJudge fun _ => true) y = 1 ∧
      NatProbabilityOfYes (coin half) (natJudge fun _ => false) y = 0 := by
  simp [NatProbabilityOfYes, natSettledYesEvent_examples]

#print axioms NonVacuity4b.natProbabilityOfYes_examples

/-- A reliability of 1, and a judge that is wrong. -/
theorem natVerifiesWithReliability_examples :
    NatVerifiesWithReliability (coin half) (natJudge fun _ => true) Set.univ 1 ∧
      ¬ NatVerifiesWithReliability (coin half) (natJudge fun _ => false) Set.univ 1 := by
  refine ⟨⟨fun y _ => (natProbabilityOfYes_examples y).1.ge, fun y hy => absurd trivial hy⟩, fun h => ?_⟩
  have := h.1 (fun _ => 0) trivial
  rw [(natProbabilityOfYes_examples _).2] at this
  linarith

#print axioms NonVacuity4b.natVerifiesWithReliability_examples

/-- The verdicts of a computable judge of the specification are an effective judge of the repository. -/
theorem computableNat_iff (J : NatRandomizedMethod) :
    ComputableNatRandomizedMethod J ↔ EffJudge fun (r : Cantor) (l : List ℕ) => J.verdict l r :=
  Bridge.spec_unifComputable_iff J.verdict

#print axioms NonVacuity4b.computableNat_iff

/-- Verification with reliability p by a computable judge, for natural-number answers. -/
theorem natTwoSided_iff (H : Set NatBehaviour) (p : ℝ) :
    (∃ J : NatRandomizedMethod, ComputableNatRandomizedMethod J ∧
      NatVerifiesWithReliability (coin half) J H p) ↔ EffTwoSided p H := by
  have hs : ∀ (J : NatRandomizedMethod) (y : NatBehaviour), NatProbabilityOfYes (coin half) J y =
      (coin half).real (Settles (fun (r : Cantor) (l : List ℕ) => J.verdict l r) y) := fun J y => by
    simp only [NatProbabilityOfYes, NatSettledYesEvent, Settles, Bridge.spec_natPrefix_eq, ge_iff_le]
    rfl
  constructor
  · rintro ⟨J, hJ, h1, h2⟩
    exact ⟨_, (computableNat_iff J).1 hJ, fun y => ⟨fun hy => hs J y ▸ h1 y hy, fun hy => hs J y ▸ h2 y hy⟩⟩
  · rintro ⟨M, hM, h⟩
    let J : NatRandomizedMethod := ⟨fun l r => M r l, fun l c => measurableSet_unif hM l c⟩
    exact ⟨J, (computableNat_iff J).2 hM, fun y hy => (hs J y).symm ▸ (h y).1 hy,
      fun y hy => (hs J y).symm ▸ (h y).2 hy⟩

#print axioms NonVacuity4b.natTwoSided_iff

/-- A hypothesis whose complement is effectively verifiable in the limit is Σ¹₁. -/
theorem sigma11Cl_of_compl {H : Set NatBehaviour} (h : EffLimitVerifiableN Hᶜ) : Sigma11Cl H := by
  obtain ⟨M, hM, h⟩ := h
  rw [Normal.sigma11Cl_iff_S11]
  have hop : Normal.Op fun (c : (Unit × ℕ) × ℕ) (y : ℕ → ℕ) => c.1.2 ≤ c.2 ∧ M (prefN y c.2) = false := by
    refine ⟨fun c _ => c.2, fun c _ l => decide (c.1.2 ≤ c.2) && !M l,
      Computable.snd.comp Computable.fst, ?_, fun c y => ?_⟩
    · exact (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
        (Primrec.nat_le.decide.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)).to_comp
        (Primrec.not.to_comp.comp (hM.comp (Computable.snd.comp Computable.snd)))
    · simp
  refine (Normal.S11.of_op hop).exists.forall.of_iff fun _ y => ?_
  have := (h y).not
  simp only [Set.mem_compl_iff, not_not] at this
  rw [this]
  push Not
  simp

#print axioms NonVacuity4b.sigma11Cl_of_compl

/-- Effectively verifiable with certainty implies effectively verifiable in the limit. -/
theorem effLimit_of_surely {A : Set NatBehaviour} {M : List ℕ → Bool} (hM : Computable M)
    (h : ∀ y, y ∈ A ↔ ∃ n, M (prefN y n) = true) : EffLimitVerifiableN A := by
  let R : ℕ → List ℕ → Bool := fun i l => !decide (i ≤ l.length) || M (l.take i)
  refine ⟨sigmaM R, (computable_sigmaM (β := Unit) (R := fun _ => R) ?_).comp
    (Computable.const ()) Computable.id, fun y => ?_⟩
  · exact (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp.comp
      (Primrec.not.comp (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))).to_comp
      (hM.comp (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to_comp)
  · rw [sigmaM_spec, h]
    refine exists_congr fun i => ?_
    have ht : ∀ t, i ≤ t → (prefN y t).take i = prefN y i := fun t hit => by
      simp only [← Bridge.map_range_eq, ← List.map_take, List.take_range, min_eq_left hit]
    simp only [R, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, length_prefN]
    constructor
    · intro hi t
      by_cases hit : i ≤ t
      · exact Or.inr (by rw [ht t hit]; exact hi)
      · exact Or.inl hit
    · intro hi
      have := (hi i).resolve_left (not_not.2 le_rfl)
      rwa [ht i le_rfl] at this

#print axioms NonVacuity4b.effLimit_of_surely

/-- With reliability p > 1/2 and an element inside, p is at most 1 and coins can be left out. -/
theorem reliability_iff {A H : Set NatBehaviour} (hne : H.Nonempty) (hA : A = H ∨ A = Hᶜ) :
    (∃ J : NatRandomizedMethod, ∃ p : ℝ, 1 / 2 < p ∧ ComputableNatRandomizedMethod J ∧
      NatVerifiesWithReliability (coin half) J A p) ↔ EffLimitVerifiableN A := by
  constructor
  · rintro ⟨J, p, hp, hJ, hv⟩
    have h01 : ∀ y, 0 ≤ NatProbabilityOfYes (coin half) J y ∧ NatProbabilityOfYes (coin half) J y ≤ 1 :=
      fun y => ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
    have hp1 : p ≤ 1 := by
      obtain ⟨y, hy⟩ := hne
      rcases hA with rfl | rfl
      · exact (hv.1 y hy).trans (h01 y).2
      · have := (h01 y).1.trans (hv.2 y (not_not.2 hy)); linarith
    exact (effTwoSided_iff hp hp1 A).1 ((natTwoSided_iff A p).1 ⟨J, hJ, hv⟩)
  · intro h
    obtain ⟨J, hJ, hv⟩ := (natTwoSided_iff A 1).2 ((effTwoSided_iff (by norm_num) le_rfl A).2 h)
    exact ⟨J, 1, by norm_num, hJ, hv⟩

#print axioms NonVacuity4b.reliability_iff

/-- The functions with a witness format verified in the limit with some reliability p > 1/2 are the
hyperarithmetical ones. -/
theorem limitFormat_iff (f : ℕ → ℕ) :
    HasRandomizedNatLimitWitnessFormat (coin half) f ↔ Hyperarithmetical f := by
  rw [Bridge.spec_hyperarithmetical_iff]
  constructor
  · rintro ⟨Φ, H, hF, h⟩
    have h1 := (Bridge.spec_isWitnessFormat_iff f Φ H).1 hF
    by_contra hf
    exact thm14b_special hf ⟨_, H, h1, Or.inr ((reliability_iff h1.2.1 (Or.inl rfl)).1 h)⟩
  · intro hf
    obtain ⟨Φ, H, h1, h2⟩ := thm14_iff.1 hf
    obtain ⟨Φ', h'⟩ := (Bridge.spec_exists_witnessFormat_iff f H).2 ⟨Φ, h1⟩
    exact ⟨Φ', H, h', (reliability_iff h1.2.1 (Or.inl rfl)).2 (effLimit_of_effRefutable h2)⟩

#print axioms NonVacuity4b.limitFormat_iff

/-- The same for the formats whose complement is verified in the limit. -/
theorem refutableFormat_iff (f : ℕ → ℕ) :
    HasRandomizedNatRefutableWitnessFormat (coin half) f ↔ Hyperarithmetical f := by
  rw [Bridge.spec_hyperarithmetical_iff]
  constructor
  · rintro ⟨Φ, H, hF, h⟩
    have h1 := (Bridge.spec_isWitnessFormat_iff f Φ H).1 hF
    exact hyperarithmetic_of_format h1 (sigma11Cl_of_compl ((reliability_iff h1.2.1 (Or.inr rfl)).1 h))
  · intro hf
    obtain ⟨Φ, H, h1, M, hM, h2⟩ := thm14_iff.1 hf
    obtain ⟨Φ', h'⟩ := (Bridge.spec_exists_witnessFormat_iff f H).2 ⟨Φ, h1⟩
    refine ⟨Φ', H, h', (reliability_iff h1.2.1 (Or.inr rfl)).2 (effLimit_of_surely hM h2)⟩

#print axioms NonVacuity4b.refutableFormat_iff

/-- Some function has both kinds of format, some function has neither. -/
theorem randomizedFormat_examples :
    (∃ f, HasRandomizedNatLimitWitnessFormat (coin half) f ∧
      HasRandomizedNatRefutableWitnessFormat (coin half) f) ∧
    ∃ f, ¬ HasRandomizedNatLimitWitnessFormat (coin half) f ∧
      ¬ HasRandomizedNatRefutableWitnessFormat (coin half) f := by
  have h0 : HasRandomizedNatLimitWitnessFormat (coin half) fun _ => 0 :=
    ⟨⟨fun _ => some 0, Computable.const _, fun _ _ _ _ _ h => h⟩, Set.univ,
      ⟨⟨fun _ => 0, trivial⟩, fun _ _ _ => ⟨0, rfl⟩⟩, natJudge fun _ => true, 1, by norm_num,
      ⟨fun _ => some true, Computable.const _, fun _ _ _ _ _ h => h, fun _ _ => ⟨0, rfl⟩⟩,
      natVerifiesWithReliability_examples.1⟩
  refine ⟨⟨_, h0, (refutableFormat_iff _).2 ((limitFormat_iff _).1 h0)⟩, ?_⟩
  simp only [limitFormat_iff, refutableFormat_iff, and_self]
  exact Negative.exists_not_hyp

#print axioms NonVacuity4b.randomizedFormat_examples

/-- Some judge is computable, some is not. -/
theorem computableNatRandomizedMethod_examples :
    (∃ J, ComputableNatRandomizedMethod J) ∧ ∃ J, ¬ ComputableNatRandomizedMethod J := by
  refine ⟨⟨natJudge fun _ => true, fun _ => some true, Computable.const _, fun _ _ _ _ _ h => h,
    fun _ _ => ⟨0, rfl⟩⟩, ?_⟩
  classical
  -- the judge that recognizes a function without a format would give that function a format
  obtain ⟨f, hf⟩ := Negative.exists_not_hyp
  let M : NatMethod := fun l => decide (l = prefN f l.length)
  refine ⟨natJudge M, fun hJ => hf ((limitFormat_iff f).1 ?_)⟩
  have hs : ∀ y, NatSettledYesEvent (natJudge M) y = {_r | y = f} := fun y => by
    ext r
    simp only [NatSettledYesEvent, natJudge, M, Bridge.spec_natPrefix_eq, length_prefN,
      decide_eq_true_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, h⟩
      funext n
      have := congrArg (fun l => l[n]?) (h (max N (n + 1)) (le_max_left _ _))
      simpa only [Interactive.getElem?_prefN, ite_eq_left (Nat.lt_of_lt_of_le n.lt_succ_self
        (le_max_right N (n + 1))), Option.some.injEq] using this
    · rintro rfl; exact ⟨0, fun _ _ => rfl⟩
  refine ⟨⟨fun p => p.1[p.2]?, Primrec.list_getElem?.to_comp, ?_⟩, {f}, ⟨⟨f, rfl⟩, ?_⟩,
    natJudge M, 1, by norm_num, hJ, fun y hy => ?_, fun y hy => ?_⟩
  · rintro s _ n a ⟨u, rfl⟩ h
    have hn : n < s.length := by
      by_contra hc
      rw [List.getElem?_eq_none (not_lt.1 hc)] at h; cases h
    simpa [List.getElem?_append_left hn] using h
  · rintro y rfl n
    exact ⟨n + 1, by simp [natPrefix]⟩
  · rw [NatProbabilityOfYes, hs, Set.mem_singleton_iff.1 hy]; simp
  · rw [NatProbabilityOfYes, hs]
    have : ¬ y = f := hy
    simp [this]

#print axioms NonVacuity4b.computableNatRandomizedMethod_examples

/-! ## Questioning judges -/

/-- The judge that asks the questions 0, 1, 2, … and looks at its first coin only. -/
def orderJudge : RandomizedQuestioningJudge where
  question h _ := h.length
  question_event _ _ := MeasurableSet.const _
  verdict _ r := r 0
  verdict_event _ _ := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const

/-- There is a randomized questioning judge. -/
theorem randomizedQuestioningJudge_nonempty : Nonempty RandomizedQuestioningJudge := ⟨orderJudge⟩

#print axioms NonVacuity4b.randomizedQuestioningJudge_nonempty

/-- The first two entries of its transcript. -/
theorem transcript_example (ω r : Behaviour) :
    randomizedQuestioningTranscript orderJudge ω r 2 = [(0, ω 0), (1, ω 1)] := rfl

#print axioms NonVacuity4b.transcript_example

/-! ## The true sentences -/

/-- The true sentences are neither all sentences nor none. -/
theorem trueSentenceBehaviour_examples (E : ArithmeticEnumeration) :
    (∃ n, TrueSentenceBehaviour E n = true) ∧ ∃ n, TrueSentenceBehaviour E n = false := by
  obtain ⟨n, hn⟩ := E.sentence_complete _ NonVacuity2.isArithSentence_examples.1
  have hs : IsArithSentence (.neg NonVacuity2.zeroEq) := NonVacuity2.isArithSentence_examples.1
  obtain ⟨m, hm⟩ := E.sentence_complete _ hs
  refine ⟨⟨n, ?_⟩, m, ?_⟩
  · simpa [TrueSentenceBehaviour, hn] using NonVacuity2.trueInNat_examples.1
  · simpa [TrueSentenceBehaviour, hm] using NonVacuity2.trueInNat_examples.2

#print axioms NonVacuity4b.trueSentenceBehaviour_examples

/-- The hypothesis has exactly one element, and there are other behaviours. -/
theorem exactlyTrueSentences_examples (E : ArithmeticEnumeration) :
    (ExactlyTrueSentencesHypothesis E).Nonempty ∧ ExactlyTrueSentencesHypothesis E ≠ Set.univ := by
  refine ⟨⟨_, rfl⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (trueSentenceBehaviour_examples E).2
  have h1 : (fun _ => true) ∈ ExactlyTrueSentencesHypothesis E := by rw [h]; trivial
  have := congrFun h1 n
  simp [hn] at this

#print axioms NonVacuity4b.exactlyTrueSentences_examples

end NonVacuity4b
