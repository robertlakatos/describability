import Bridge4b
import NegativeLemmas

/-!
# Judges with coin tosses and judges with an oracle

Bridges for the definitions of `Challenge4b.lean`: the judges of the specification with a given
reliability, or with probability one, against the notions of the repository; and computability from
an oracle by a coherent procedure (specification) against a computable relation (repository).
-/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor pref coin half)
open Describability.RandomJudge

namespace Bridge4b

/-! ## Judges with coin tosses -/

/-- A measurable judge of the repository as a judge of the specification; its questions are constant. -/
def ofJudge (M : Cantor → List Bool → Bool) (hM : MeasurableJudge M) : RandomizedMethod where
  question _ _ := 0
  question_event _ _ := MeasurableSet.const _
  verdict l r := M r l
  verdict_event := (Bridge.spec_verdictEvent_iff fun l r => M r l).2 hM

/-- The verdicts of a judge of the specification are events. -/
theorem measurable_toJudge (J : RandomizedMethod) : MeasurableJudge (Bridge.toJudge J) :=
  (Bridge.spec_verdictEvent_iff J.verdict).1 J.verdict_event

#print axioms Bridge4b.measurable_toJudge

/-- Constant questions are computable from the coin tosses. -/
theorem unifComputable_const : UnifComputable fun (_ : Cantor) (_ : List Bool) => (0 : ℕ) :=
  ⟨fun _ c _ => decide (0 = c), (Primrec.eq.decide.comp (Primrec.const 0)
    (Primrec.fst.comp Primrec.snd)).to_comp, fun _ _ c => by simp⟩

#print axioms Bridge4b.unifComputable_const

/-- An effective judge of the repository is a computable judge of the specification. -/
theorem computable_ofJudge {M : Cantor → List Bool → Bool} (hM : EffJudge M) :
    ComputableRandomizedMethod (ofJudge M hM.measurable) :=
  (Bridge.spec_computableRandomizedMethod_iff _).2 ⟨hM, unifComputable_const⟩

#print axioms Bridge4b.computable_ofJudge

/-- “Verifies with reliability p” is the repository's two-sided p-verification, for arbitrary judges. -/
theorem spec_twoSided_iff (H : Set Behaviour) (p : ℝ) :
    (∃ J : RandomizedMethod, VerifiesWithReliability (coin half) J H p) ↔ TwoSided p H := by
  constructor
  · rintro ⟨J, h1, h2⟩
    refine ⟨Bridge.toJudge J, measurable_toJudge J, fun ω => ?_⟩
    rw [← Bridge.spec_probabilityOfYes_eq]
    exact ⟨h1 ω, h2 ω⟩
  · rintro ⟨M, hM, h⟩
    refine ⟨ofJudge M hM, fun ω hω => ?_, fun ω hω => ?_⟩ <;> rw [Bridge.spec_probabilityOfYes_eq]
    · exact (h ω).1 hω
    · exact (h ω).2 hω

#print axioms Bridge4b.spec_twoSided_iff

/-- “Verifies with reliability p” is the repository's two-sided p-verification, for computable judges. -/
theorem spec_effTwoSided_iff (H : Set Behaviour) (p : ℝ) :
    (∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      VerifiesWithReliability (coin half) J H p) ↔ EffTwoSided p H := by
  constructor
  · rintro ⟨J, hJ, h1, h2⟩
    refine ⟨Bridge.toJudge J, ((Bridge.spec_computableRandomizedMethod_iff J).1 hJ).1, fun ω => ?_⟩
    rw [← Bridge.spec_probabilityOfYes_eq]
    exact ⟨h1 ω, h2 ω⟩
  · rintro ⟨M, hM, h⟩
    refine ⟨ofJudge M hM.measurable, computable_ofJudge hM, fun ω hω => ?_, fun ω hω => ?_⟩ <;>
      rw [Bridge.spec_probabilityOfYes_eq]
    · exact (h ω).1 hω
    · exact (h ω).2 hω

#print axioms Bridge4b.spec_effTwoSided_iff

/-- “Probability one exactly on H” is the repository's verification with probability 1, for arbitrary
judges. -/
theorem spec_almostSure_iff (H : Set Behaviour) :
    (∃ J : RandomizedMethod, ∀ ω, ProbabilityOfYes (coin half) J ω = 1 ↔ ω ∈ H) ↔
      AlmostSureVerifiable H := by
  constructor
  · rintro ⟨J, h⟩
    refine ⟨Bridge.toJudge J, measurable_toJudge J, fun ω => ?_⟩
    rw [← Bridge.spec_probabilityOfYes_eq]
    exact (h ω).symm
  · rintro ⟨M, hM, h⟩
    refine ⟨ofJudge M hM, fun ω => ?_⟩
    rw [Bridge.spec_probabilityOfYes_eq]
    exact (h ω).symm

#print axioms Bridge4b.spec_almostSure_iff

/-- “Probability one exactly on H” is the repository's verification with probability 1, for computable
judges. -/
theorem spec_effAlmostSure_iff (H : Set Behaviour) :
    (∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
      ∀ ω, ProbabilityOfYes (coin half) J ω = 1 ↔ ω ∈ H) ↔ EffAlmostSureVerifiable H := by
  constructor
  · rintro ⟨J, hJ, h⟩
    refine ⟨Bridge.toJudge J, ((Bridge.spec_computableRandomizedMethod_iff J).1 hJ).1, fun ω => ?_⟩
    rw [← Bridge.spec_probabilityOfYes_eq]
    exact (h ω).symm
  · rintro ⟨M, hM, h⟩
    refine ⟨ofJudge M hM.measurable, computable_ofJudge hM, fun ω => ?_⟩
    rw [Bridge.spec_probabilityOfYes_eq]
    exact (h ω).symm

#print axioms Bridge4b.spec_effAlmostSure_iff

/-- The judge that only looks at its first coin settles on yes with probability 1/2, whatever the answers are. -/
theorem singleCoinToss_prob (ω : Behaviour) :
    ProbabilityOfYes (coin half) SingleCoinTossJudge ω = 1 / 2 := by
  have : SettledYesEvent SingleCoinTossJudge ω = {r | r 0 = true} :=
    Set.ext fun r => ⟨fun ⟨N, hN⟩ => hN N le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩
  rw [ProbabilityOfYes, this]
  exact (congrArg ENNReal.toReal (CantorSpace.coin_first half)).trans (by simp [half])

#print axioms Bridge4b.singleCoinToss_prob

/-- “An intersection of countably many hypotheses verifiable in the limit”. -/
theorem spec_countableIntersection_iff (H : Set Behaviour) :
    IsCountableIntersectionOfLimitVerifiable H ↔
      ∃ A : ℕ → Set (ℕ → Bool), (∀ e, Interactive.LimitVerifiableN (A e)) ∧ H = ⋂ e, A e := by
  refine exists_congr fun A => and_congr (forall_congr' fun n =>
    (Bridge.spec_verifiableInLimit_iff (A n))) ?_
  rw [Set.ext_iff]
  exact forall_congr' fun ω => by rw [Set.mem_iInter]

#print axioms Bridge4b.spec_countableIntersection_iff

/-- The transcript of the questioning judge is the repository's transcript. -/
theorem spec_transcript_eq (J : RandomizedQuestioningJudge) (ω r : Behaviour) (n : ℕ) :
    randomizedQuestioningTranscript J ω r n = Interactive.run (fun h => J.question h r) ω n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [randomizedQuestioningTranscript, Interactive.run, ih]

#print axioms Bridge4b.spec_transcript_eq

/-! ## Computability from an oracle -/

section Oracle

variable {β γ : Type} [Primcodable β] [Primcodable γ]

/-- “Computable relative to the oracle x”: a finite procedure that keeps its output (specification)
against a relation that is computable and holds on some finite part of x (repository). -/
theorem spec_oracleComputableFrom_iff (x : NatBehaviour) (g : β → γ) :
    OracleComputableFrom x g ↔ Oracle.RecFn x g := by
  classical
  have htake : ∀ {m n : ℕ}, m ≤ n → (prefN x n).take m = prefN x m := fun {m n} h => by
    simp only [← Bridge.map_range_eq, ← List.map_take, List.take_range, min_eq_left h]
  constructor
  · rintro ⟨Φ, h⟩
    have hdec : Computable₂ fun (a b : Option γ) => decide (a = b) :=
      (Primrec.eq (α := Option γ)).decide.to_comp
    refine ⟨fun b c w => decide (Φ.run (w, b) = some c), ?_, fun b c => ?_⟩
    · exact hdec.comp (Φ.computable_run.comp (Computable.pair
        (Computable.snd.comp Computable.snd) Computable.fst))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd))
    · simp only [decide_eq_true_eq, ← Bridge.spec_natPrefix_eq]
      constructor
      · rintro rfl; exact h b
      · rintro ⟨L, hL⟩
        obtain ⟨k, hk⟩ := h b
        have hext : ∀ {m n : ℕ}, m ≤ n → ∃ w, natPrefix x n = natPrefix x m ++ w := by
          intro m n hmn
          refine ⟨(natPrefix x n).drop m, ?_⟩
          conv_lhs => rw [← List.take_append_drop m (natPrefix x n)]
          rw [Bridge.spec_natPrefix_eq, Bridge.spec_natPrefix_eq, htake hmn]
        have h1 := Φ.coherent _ _ b _ (hext (le_max_left L k)) hL
        have h2 := Φ.coherent _ _ b _ (hext (le_max_right L k)) hk
        rw [h1] at h2
        exact (Option.some.inj h2).symm
  · rintro ⟨D, hD, h⟩
    let T : β → List ℕ → ℕ → Option γ := fun b u n =>
      (Encodable.decode (α := γ) n.unpair.2).bind fun c =>
        bif D b c (u.take n.unpair.1) then some c else none
    have hT : Computable fun p : β × List ℕ × ℕ => T p.1 p.2.1 p.2.2 := by
      have hdec : Computable fun p : β × List ℕ × ℕ =>
          (Encodable.decode (α := γ) p.2.2.unpair.2 : Option γ) :=
        Computable.decode.comp (Computable.snd.comp
          (Computable.unpair.comp (Computable.snd.comp Computable.snd)))
      have hDc : Computable fun q : (β × List ℕ × ℕ) × γ =>
          D q.1.1 q.2 (q.1.2.1.take q.1.2.2.unpair.1) :=
        hD.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair
          Computable.snd ((Primrec.list_take.to_comp).comp
            (Computable.fst.comp (Computable.unpair.comp
              (Computable.snd.comp (Computable.snd.comp Computable.fst))))
            (Computable.fst.comp (Computable.snd.comp Computable.fst)))))
      exact Computable.option_bind hdec (Computable.cond hDc
        (Computable.option_some.comp Computable.snd) (Computable.const none))
    have hTval : ∀ b n c, T b (prefN x n) n = some c → c = g b := by
      intro b n c hc
      simp only [T, Option.bind_eq_some_iff] at hc
      obtain ⟨c', -, hc'⟩ := hc
      cases hD' : D b c' ((prefN x n).take n.unpair.1) with
      | false => rw [hD'] at hc'; cases hc'
      | true =>
        rw [hD'] at hc'
        have : c' = c := Option.some.inj hc'
        subst this
        rw [htake (Nat.unpair_left_le n)] at hD'
        exact ((h b c').2 ⟨_, hD'⟩).symm
    refine ⟨⟨fun p => Bridge.firstSome (T p.2) p.1, (Bridge.computable_firstSome hT).comp
      (Computable.snd.pair Computable.fst), ?_⟩, fun b => ?_⟩
    · rintro u _ s c ⟨w, rfl⟩ hu
      exact Bridge.firstSome_append _ u w c hu
    · obtain ⟨L, hL⟩ := (h b (g b)).1 rfl
      have hex : ∃ n, T b (prefN x n) n = some (g b) := by
        refine ⟨Nat.pair L (Encodable.encode (g b)), ?_⟩
        have hle : L ≤ Nat.pair L (Encodable.encode (g b)) := Nat.left_le_pair _ _
        simp [T, htake hle, hL]
      refine ⟨Nat.find hex, (Bridge.firstSome_eq_some _ _ _).2 ⟨Nat.find hex, ?_, ?_, fun m hm => ?_⟩⟩
      · simp [natPrefix]
      · rw [Bridge.spec_natPrefix_eq, htake le_rfl]; exact Nat.find_spec hex
      · rw [Bridge.spec_natPrefix_eq, htake hm.le]
        cases hc : T b (prefN x m) m with
        | none => rfl
        | some c => exact absurd (hTval b m c hc ▸ hc) (Nat.find_min hex hm)

#print axioms Bridge4b.spec_oracleComputableFrom_iff

end Oracle

/-- “Verifiable in the limit relative to the oracle x”. -/
theorem spec_relVerifiesInLimit_iff (x : NatBehaviour) (H : Set Behaviour) :
    RelVerifiesInLimit x H ↔ Oracle.EffLimitVerifiableRel x H := by
  refine exists_congr fun M => and_congr (spec_oracleComputableFrom_iff x M) ?_
  refine (Bridge.spec_verifiesInLimit_iff M H).trans (forall_congr' fun ω => ?_)
  rfl

#print axioms Bridge4b.spec_relVerifiesInLimit_iff

end Bridge4b
