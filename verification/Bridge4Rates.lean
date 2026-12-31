import Bridge4Random

/-!
# Hypotheses about the winning rate and about winning every round

Here the behaviour is the yes/no sequence of won and lost rounds, so the repository's theorems are
used for transcripts whose rounds are the outcomes themselves.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace Bridge4

open Describability Describability.Interactive

/-- “The lower limit is greater than c”. -/
theorem lowerRate_eq (c : ℚ) : {w : Behaviour | LowerRateHypothesis w c} =
    {y : ℕ → Bool | (c : ℝ) < liminf (Bell.rate (fun b : Bool => b) y) atTop} := by
  simp only [LowerRateHypothesis, observedLower_eq]

#print axioms Bridge4.lowerRate_eq

/-- “The upper limit is greater than c”. -/
theorem upperRate_eq (c : ℚ) : {w : Behaviour | UpperRateHypothesis w c} =
    {y : ℕ → Bool | (c : ℝ) < limsup (Bell.rate (fun b : Bool => b) y) atTop} := by
  simp only [UpperRateHypothesis, observedUpper_eq]

#print axioms Bridge4.upperRate_eq

/-- “The lower limit is greater than c” is effectively verifiable in the limit. -/
theorem lowerRate_effectivelyVerifiable {c : ℚ} (hc0 : 0 ≤ c) :
    EffectivelyVerifiableInLimit {w : Behaviour | LowerRateHypothesis w c} := by
  rw [behaviour_effectivelyVerifiableInLimit_iff, lowerRate_eq]
  have h := Bell.rate_effLimitVerifiable (w := fun b : Bool => b) Computable.id c.num.toNat (c.den - 1)
  have hd : ((c.den - 1 : ℕ) : ℝ) + 1 = c.den := by
    exact_mod_cast Nat.sub_add_cancel c.den_pos
  have hn : ((c.num.toNat : ℕ) : ℝ) = c.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hc0)
  rwa [hd, hn, ← Rat.cast_def] at h

#print axioms Bridge4.lowerRate_effectivelyVerifiable

/-- “The lower limit is greater than c” is not refutable in the limit. -/
theorem lowerRate_not_refutable {c : ℚ} (hc0 : (0 : ℝ) ≤ c) (hc1 : (c : ℝ) < 1) :
    ¬ ∃ V : Method, VerifiesInLimit V {w : Behaviour | LowerRateHypothesis w c}ᶜ := by
  rw [behaviour_verifiableInLimit_iff, lowerRate_eq]
  exact Bell.rate_not_limitRefutable (t₁ := true) (t₀ := false) rfl rfl hc0 hc1

#print axioms Bridge4.lowerRate_not_refutable

/-- “The lower limit is greater than c” is neither verifiable nor refutable with certainty. -/
theorem lowerRate_not_certain {c : ℚ} (hc0 : (0 : ℝ) ≤ c) (hc1 : (c : ℝ) < 1) :
    (¬ ∃ V : Method, VerifiesWithCertainty V {w : Behaviour | LowerRateHypothesis w c}) ∧
      ¬ ∃ V : Method, VerifiesWithCertainty V {w : Behaviour | LowerRateHypothesis w c}ᶜ := by
  rw [behaviour_verifiableWithCertainty_iff, behaviour_verifiableWithCertainty_iff, lowerRate_eq]
  exact Bell.rate_not_surely (t₁ := true) (t₀ := false) rfl rfl hc0 hc1

#print axioms Bridge4.lowerRate_not_certain

/-- “The upper limit is greater than c” is not verifiable in the limit. -/
theorem upperRate_not_verifiable {c : ℚ} (hc0 : (0 : ℝ) ≤ c) (hc1 : (c : ℝ) < 1) :
    ¬ ∃ V : Method, VerifiesInLimit V {w : Behaviour | UpperRateHypothesis w c} := by
  rw [behaviour_verifiableInLimit_iff, upperRate_eq]
  exact Bell.rateSup_not_limitVerifiable (t₁ := true) (t₀ := false) rfl rfl hc0 hc1

#print axioms Bridge4.upperRate_not_verifiable

/-- “Every round is won” is not verifiable with certainty. -/
theorem allWins_not_certain :
    ¬ ∃ V : Method, VerifiesWithCertainty V {w : Behaviour | ∀ n, w n = true} := by
  rw [behaviour_verifiableWithCertainty_iff]
  exact Bell.wins_not_surelyVerifiable (w := fun b : Bool => b) (t₁ := true) (t₀ := false) rfl rfl

#print axioms Bridge4.allWins_not_certain

/-- “Some round is lost” is verifiable with certainty. -/
theorem someLoss_certain :
    ∃ V : Method, VerifiesWithCertainty V {w : Behaviour | ∃ n, w n = false} := by
  refine ⟨fun l => l.any (!·), fun ω => ?_⟩
  simp only [Set.mem_ofPred_eq, boolPrefix, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, Bool.not_eq_true']
  exact ⟨fun ⟨n, h⟩ => ⟨n + 1, n, n.lt_succ_self, h⟩, fun ⟨_, n, _, h⟩ => ⟨n, h⟩⟩

#print axioms Bridge4.someLoss_certain

/-- “Every round is won” is verifiable in the limit. -/
theorem allWins_limit :
    ∃ V : Method, VerifiesInLimit V {w : Behaviour | ∀ n, w n = true} := by
  rw [behaviour_verifiableInLimit_iff]
  obtain ⟨M, -, h⟩ := Bell.wins_effLimitVerifiable (w := fun b : Bool => b) Computable.id
  exact ⟨M, h⟩

#print axioms Bridge4.allWins_limit

/-- What is not verifiable in the limit is neither verifiable nor refutable with certainty. -/
theorem none_of_not_limit {Question : Type} {H : Set (ℕ → Question)} (h : ¬ LimitVerifiableN H) :
    (¬ ∃ V : QuestionMethod Question, QuestionVerifiesWithCertainty V H) ∧
      (¬ ∃ V : QuestionMethod Question, QuestionVerifiesWithCertainty V Hᶜ) ∧
      ¬ ∃ V : QuestionMethod Question, QuestionVerifiesInLimit V H := by
  rw [verifiableWithCertainty_iff, verifiableWithCertainty_iff, verifiableInLimit_iff]
  exact ⟨fun h' => h (limit_of_surely h'), fun h' => h (limit_of_surely_compl h'), h⟩

#print axioms Bridge4.none_of_not_limit

end Bridge4
