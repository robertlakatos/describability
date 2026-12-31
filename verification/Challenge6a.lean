import Challenge4b

open MeasureTheory
open scoped ENNReal
open Classical

/-! The text of the three statements and of the definition below is by GPT-6. It is taken word for word, with the
docstrings, from its file `Challenge6b.lean` as frozen in commit `9faade0`. That file imports `Challenge6.lean`, which
does not compile, but these three use only definitions of files that do. With the author's permission Claude Code took
them out and wrote this header; nothing else was changed (checked by `extract-check.py`). -/

namespace Part6

/-- “With yes–no answers the hypothesis {χ} is refutable with certainty relative to x exactly if χ≤_T x.” (B.18(c)) -/
theorem spec_18c_refutable (x : NatBehaviour) (χ : Behaviour) :
    RelRefutesWithCertainty x {χ} ↔ OracleComputableFrom x χ := by
  sorry

/-- “The same condition characterizes when {χ} is verifiable in the limit relative to x.” (B.18(c)) -/
theorem spec_18c_limit (x : NatBehaviour) (χ : Behaviour) :
    RelVerifiesInLimit x {χ} ↔ OracleComputableFrom x χ := by
  sorry

/-- “A computable randomized questioning judge computes its questions and verdicts from coherent finite prefixes of the coin sequence.” (B.21(e)) -/
def ComputableRandomizedQuestioningJudge (J : RandomizedQuestioningJudge) : Prop :=
  ∃ qrun : List (ℕ × Bool) × List Bool → Option ℕ,
  ∃ vrun : List (ℕ × Bool) × List Bool → Option Bool,
    Computable qrun ∧ Computable vrun ∧
    (∀ s u v q, (∃ w, v = u ++ w) → qrun (s, u) = some q →
      qrun (s, v) = some q) ∧
    (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b →
      vrun (s, v) = some b) ∧
    (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

/-- “For every computable randomized questioning judge there is a computable passive judge that settles on yes for exactly the same sequences of tosses.” (B.21(e)) -/
theorem spec_21e_computable (J : RandomizedQuestioningJudge)
    (hcomp : ComputableRandomizedQuestioningJudge J) :
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  sorry

end Part6
