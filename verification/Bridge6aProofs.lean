import Bridge4bJudges
import Bridge6a
import PaperB

/-!
# Computable questioning judges of `Challenge6a.lean`

The passive judge of the repository, for a questioning judge that is computable in the sense of the specification. A
judge that no computable passive judge can replace shows that the computability is needed.
-/

open MeasureTheory
open Describability Describability.RandomJudge
open Describability.CantorSpace (Cantor coin half)
open Part6

namespace Bridge6a

/-- The passive judge of a computable questioning judge is computable. -/
theorem exists_computable_passive (J : RandomizedQuestioningJudge)
    (hcomp : ComputableRandomizedQuestioningJudge J) :
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n → J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  obtain ⟨qrun, vrun, h1, h2, h3, h4, h5, h6⟩ := hcomp
  have hq := (Bridge.spec_unifComputable_iff J.question).1 ⟨qrun, h1, h3, h5⟩
  have hv := (Bridge.spec_unifComputable_iff J.verdict).1 ⟨vrun, h2, h4, h6⟩
  obtain ⟨M, hM, h⟩ := PaperB.b21e_computable hq hv
  refine ⟨Bridge4b.ofJudge M hM.measurable, Bridge4b.computable_ofJudge hM, fun ω r => ?_⟩
  have e := Set.ext_iff.1 (h ω) r
  simp only [Bridge4b.spec_transcript_eq, Bridge.boolPrefix_eq_prefN]
  exact e.symm

#print axioms Bridge6a.exists_computable_passive

/-- The judge that asks the questions 0, 1, 2, … and says “yes” as long as the answers are those of χ. -/
def compareJudge (χ : Behaviour) : RandomizedQuestioningJudge where
  question h _ := h.length
  question_event _ _ := MeasurableSet.const _
  verdict h _ := decide (h.map Prod.snd = boolPrefix χ h.length)
  verdict_event _ _ := MeasurableSet.const _

/-- It settles on “yes” exactly for the respondent χ. -/
theorem compareJudge_settles (χ ω r : Behaviour) : (∃ N, ∀ n, N ≤ n →
    (compareJudge χ).verdict (randomizedQuestioningTranscript (compareJudge χ) ω r n) r = true) ↔ ω = χ := by
  have h : ∀ n, (randomizedQuestioningTranscript (compareJudge χ) ω r n).map Prod.snd = boolPrefix ω n ∧
      (randomizedQuestioningTranscript (compareJudge χ) ω r n).length = n := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · simp only [randomizedQuestioningTranscript, List.map_append, h1, List.map_cons, List.map_nil, boolPrefix,
          List.range_succ]
        refine congrArg (boolPrefix ω n ++ [·]) (congrArg ω ?_)
        exact h2
      · simp [randomizedQuestioningTranscript, h2]
  simp only [compareJudge, decide_eq_true_eq]
  constructor
  · rintro ⟨N, hN⟩
    funext i
    have h1 := hN (max N (i + 1)) (le_max_left _ _)
    change (randomizedQuestioningTranscript (compareJudge χ) ω r _).map Prod.snd =
      boolPrefix χ (randomizedQuestioningTranscript (compareJudge χ) ω r _).length at h1
    rw [(h _).1, (h _).2] at h1
    have h2 := congrArg (fun l => l[i]?) h1
    have hi : i < max N (i + 1) := lt_max_of_lt_right i.lt_succ_self
    simpa [boolPrefix, hi] using h2
  · rintro rfl
    refine ⟨0, fun n _ => ?_⟩
    change (randomizedQuestioningTranscript (compareJudge ω) ω r _).map Prod.snd =
      boolPrefix ω (randomizedQuestioningTranscript (compareJudge ω) ω r _).length
    rw [(h _).1, (h _).2]

#print axioms Bridge6a.compareJudge_settles

/-- If χ is not computable, no computable passive judge can replace it: a computable judge verifies no single
behaviour that is not computable. -/
theorem compareJudge_no_passive {χ : Behaviour} (hχ : ¬ Computable χ) :
    ¬ ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        (compareJudge χ).verdict (randomizedQuestioningTranscript (compareJudge χ) ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  rintro ⟨P, hP, h⟩
  have hs : ∀ ω r, r ∈ SettledYesEvent P ω ↔ ω = χ := fun ω r => (h ω r).symm.trans (compareJudge_settles χ ω r)
  have hv : VerifiesWithReliability (coin half) P {χ} 1 := by
    constructor
    · rintro ω rfl
      have : SettledYesEvent P ω = Set.univ := Set.eq_univ_of_forall fun r => (hs ω r).2 rfl
      simp [ProbabilityOfYes, this]
    · intro ω hω
      have : SettledYesEvent P ω = ∅ := Set.eq_empty_of_forall_notMem fun r hr => hω ((hs ω r).1 hr)
      simp [ProbabilityOfYes, this]
  have hc := random_thm9 (by norm_num : (1 : ℝ) / 2 < 1) le_rfl ((Bridge4b.spec_effTwoSided_iff {χ} 1).1 ⟨P, hP, hv⟩)
    ⟨χ, rfl⟩ (by rintro _ rfl; exact hχ)
  rw [Cardinal.mk_singleton] at hc
  exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).ne hc

#print axioms Bridge6a.compareJudge_no_passive

end Bridge6a
