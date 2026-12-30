import Bridge
import Describability

/-!
# Lemmas for the refutations in `negative/`

Every file in `negative/` states a deliberately wrong variant of one specified statement and
proves that the variant is false.
-/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

namespace Negative

/-- There is an unguessable sequence of question pairs (almost every sequence is one). -/
theorem exists_unguessable : ∃ z : ℕ → Bool × Bool, Unguessable z := by
  let β : Measure (Bool × Bool) := (4⁻¹ : ENNReal) • Measure.count
  have : IsProbabilityMeasure β := ⟨by
    simp [β, Measure.count_apply_finite, ENNReal.inv_mul_cancel]⟩
  obtain ⟨z, hz⟩ := (Bell.unguessable_ae β fun q => by simp [β]).exists
  exact ⟨z, (Bridge.spec_unguessable_iff z).2 hz⟩

#print axioms Negative.exists_unguessable

/-- A constant sequence of question pairs is not unguessable. -/
theorem not_unguessable_const : ¬ Unguessable fun _ : ℕ => (false, false) := fun h => by
  obtain ⟨n, hn⟩ := h (fun _ => (true, true)) (Computable.const _)
  simp at hn

#print axioms Negative.not_unguessable_const

/-- Every finite segment has a non-computable continuation. -/
theorem exists_not_computable_ext (s : List Bool) :
    ∃ ω : Behaviour, ¬ Computable ω ∧ ∀ n, s.length ≤ n → ∃ u, boolPrefix ω n = s ++ u := by
  obtain ⟨ω, hω, hn⟩ := MachineSide.exists_not_recFn (fun _ => 0) s
  refine ⟨ω, fun hc => hn (Oracle.RecFn.of_computable _ hc), fun n hsn => ?_⟩
  rw [Bridge.spec_boolPrefix_eq]
  have h1 : CantorSpace.pref ω s.length = s := hω
  refine ⟨(CantorSpace.pref ω n).drop s.length, ?_⟩
  have h2 : (CantorSpace.pref ω n).take s.length = s := by
    conv_rhs => rw [← h1]
    exact List.ext_getElem (by simp [CantorSpace.pref, hsn]) fun i _ _ => by
      simp [CantorSpace.pref]
  conv_lhs => rw [← List.take_append_drop s.length (CantorSpace.pref ω n), h2]

#print axioms Negative.exists_not_computable_ext

/-- The behaviour that is constantly "no" can be refuted with certainty by a computable method. -/
theorem refutable_zero : EffectivelyRefutableWithCertainty (KK fun _ => false) := by
  refine ⟨fun s => s.reverse.head? == some true, ?_, fun ω => ?_⟩
  · exact (Primrec.beq.comp (Primrec.list_head?.comp Primrec.list_reverse)
      (Primrec.const (some true))).to_comp.of_eq fun s => Bool.eq_iff_iff.2 (by simp)
  · simp only [Set.mem_ofPred_eq, KK, not_forall, Bool.not_eq_false]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by simp [boolPrefix, List.range_succ, hn]⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => simp [boolPrefix] at hn
      | succ n => exact ⟨n, by simpa [boolPrefix, List.range_succ] using hn⟩

#print axioms Negative.refutable_zero

/-- Some method verifies K in the limit; it is not computable. -/
theorem exists_method_K : ∃ M : Method, VerifiesInLimit M K :=
  (Bridge.spec_verifiableInLimit_iff K).2 MachineSide.K_limitVerifiable

#print axioms Negative.exists_method_K

/-- K is not effectively verifiable in the limit. -/
theorem not_eff_K : ¬ EffectivelyVerifiableInLimit K := fun h =>
  MachineSide.K_not_effLimitVerifiable ((Bridge.spec_effectivelyVerifiableInLimit_iff K).1 h)

#print axioms Negative.not_eff_K

/-- The law of the coin of the repository is a fair coin measure in the sense of the
specification. -/
theorem fair : IsFairCoinMeasure (coin half) := (Bridge.spec_isFairCoinMeasure_iff _).2 rfl

#print axioms Negative.fair

/-- The judge that ignores its coins and gives the verdicts of a method. -/
def judge (M : Method) : RandomizedMethod where
  question _ _ := 0
  question_event _ _ := MeasurableSet.const _
  verdict s _ := M s
  verdict_event _ _ := MeasurableSet.const _

/-- That judge settles on yes with probability 1 or 0. -/
theorem judge_prob (M : Method) (ω : Behaviour) :
    (EventuallySaysYes M ω → ProbabilityOfYes (coin half) (judge M) ω = 1) ∧
      (¬ EventuallySaysYes M ω → ProbabilityOfYes (coin half) (judge M) ω = 0) := by
  have := fair.1
  constructor <;> intro h
  · have : SettledYesEvent (judge M) ω = Set.univ := Set.eq_univ_of_forall fun _ => h
    simp [ProbabilityOfYes, this]
  · have : SettledYesEvent (judge M) ω = ∅ := Set.eq_empty_of_forall_notMem fun _ hr => h hr
    simp [ProbabilityOfYes, this]

#print axioms Negative.judge_prob

/-- There is a function that is not hyperarithmetical. -/
theorem exists_not_hyp : ∃ f, ¬ Hyperarithmetical f :=
  ⟨chiW, fun h => chiW_not_hyperarithmetic ((Bridge.spec_hyperarithmetical_iff _).1 h)⟩

#print axioms Negative.exists_not_hyp

end Negative
