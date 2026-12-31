import Bridge6aProofs
import Bridge3Oracle

/-!
# The specified statements of 18(c) and 21(e), proved

The statements are word for word those of `Challenge6b.lean`. The proofs go through the bridges to
`Oracle.singleton_refutable_iff` and `Oracle.singleton_limit_iff`, and to `RandomJudge.effJudge_sim` (in
`Bridge6aProofs.lean`).
-/

open MeasureTheory
open scoped ENNReal

namespace Part6

/-- “With yes–no answers the hypothesis {χ} is refutable with certainty relative to x exactly if χ≤_T x.” (B.18(c)) -/
theorem spec_18c_refutable (x : NatBehaviour) (χ : Behaviour) :
    RelRefutesWithCertainty x {χ} ↔ OracleComputableFrom x χ := by
  rw [Bridge3.relRefutable_iff, Bridge3.oracleComputableFrom_iff]
  exact Describability.Oracle.singleton_refutable_iff x χ

#print axioms Part6.spec_18c_refutable

/-- “The same condition characterizes when {χ} is verifiable in the limit relative to x.” (B.18(c)) -/
theorem spec_18c_limit (x : NatBehaviour) (χ : Behaviour) :
    RelVerifiesInLimit x {χ} ↔ OracleComputableFrom x χ := by
  rw [Bridge3.relLimit_iff, Bridge3.oracleComputableFrom_iff]
  exact Describability.Oracle.singleton_limit_iff x χ

#print axioms Part6.spec_18c_limit

/-- “For every computable randomized questioning judge there is a computable passive judge that settles on yes for exactly the same sequences of tosses.” (B.21(e)) -/
theorem spec_21e_computable (J : RandomizedQuestioningJudge)
    (hcomp : ComputableRandomizedQuestioningJudge J) :
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) :=
  Bridge6a.exists_computable_passive J hcomp

#print axioms Part6.spec_21e_computable

end Part6
