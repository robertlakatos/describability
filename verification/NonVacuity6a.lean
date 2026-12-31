import Bridge6aProofs
import Bridge3Oracle
import NonVacuity4b

/-!
# The notions of `Challenge6b.lean` that do not need the register machine are not empty

There are questioning judges that are computable in the sense of the specification and ones that are not, so the
hypothesis of `spec_21e_computable` can be satisfied and says something. Both sides of the statements of 18(c) hold for
some x and χ and fail for others.
-/

open Describability Describability.Oracle
open Part6

namespace NonVacuity6a

/-- The judge that asks the questions in order and looks at its first coin is computable; the one that compares the
answers with a χ that is not computable is not. -/
theorem computableQuestioningJudge_examples : ComputableRandomizedQuestioningJudge NonVacuity4b.orderJudge ∧
    ∃ J, ¬ ComputableRandomizedQuestioningJudge J := by
  constructor
  · refine ⟨fun p => some p.1.length, fun p => p.2[0]?,
      (Primrec.option_some.comp (Primrec.list_length.comp Primrec.fst)).to_comp,
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0)).to_comp, fun _ _ _ _ _ h => h, ?_,
      fun _ _ => ⟨0, rfl⟩, fun _ _ => ⟨1, rfl⟩⟩
    rintro s u _ b ⟨w, rfl⟩ h
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
    rw [← h]
    exact List.getElem?_append_left hi
  · obtain ⟨χ, hχ, -⟩ := Negative.exists_not_computable_ext []
    exact ⟨Bridge6a.compareJudge χ, fun h =>
      Bridge6a.compareJudge_no_passive hχ (Bridge6a.exists_computable_passive _ h)⟩

#print axioms NonVacuity6a.computableQuestioningJudge_examples

/-- For some x and χ the singleton {χ} is refutable with certainty and verifiable in the limit relative to x; for others
it is neither. -/
theorem singleton_examples :
    (∃ (x : NatBehaviour) (χ : Behaviour), RelRefutesWithCertainty x {χ} ∧ RelVerifiesInLimit x {χ}) ∧
      ∃ (x : NatBehaviour) (χ : Behaviour), ¬ RelRefutesWithCertainty x {χ} ∧ ¬ RelVerifiesInLimit x {χ} := by
  simp only [Bridge3.relRefutable_iff, Bridge3.relLimit_iff]
  constructor
  · obtain ⟨x, hx⟩ := exists_oracle fun _ : ℕ => true
    exact ⟨x, _, (singleton_refutable_iff x _).2 hx, (singleton_limit_iff x _).2 hx⟩
  · obtain ⟨χ, -, hχ⟩ := MachineSide.exists_not_recFn (fun _ => 0) []
    exact ⟨_, χ, fun h => hχ ((singleton_refutable_iff _ χ).1 h), fun h => hχ ((singleton_limit_iff _ χ).1 h)⟩

#print axioms NonVacuity6a.singleton_examples

end NonVacuity6a
