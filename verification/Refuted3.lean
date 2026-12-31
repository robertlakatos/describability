import Describability

/-!
# A false statement in part two of the independent specification

This file is about the first version of `Challenge3.lean` (commit `33ff034`, SHA-256
`b13c8afdbe5dd8660a4efed23a806ff7e7d96d300168a84e06b1fee072795555`), which does not compile, so it cannot be
imported. The four definitions below and the refuted statement are copied from it word for word; only the
namespace is ours. The second version (commit `51f849d`) states `spec_17_thm9` differently, for the
transcripts of a questioning rule; the refutation does not apply to it.

`spec_17_thm9` transfers Theorem 9 to arbitrary sequences of question–answer pairs. The questions are
natural numbers, so this is Theorem 9 for an infinite alphabet, where it fails (Proposition 18(e)):
the behaviour of Proposition 13 is not computable, and a computable method refutes its singleton with
certainty. The theorems of the repository about respondents with memory, `memory_thm9_limit` and
`memory_thm9_refutable`, speak of the transcripts that a computable questioning rule produces; there
the questions follow from the yes–no answers, and Theorem 9 holds.
-/

open Describability Set

namespace Frozen3

/-- Copied from `Challenge3.lean`: an infinite sequence of question–answer pairs. -/
abbrev Conversation := ℕ → (ℕ × Bool)
/-- Copied from `Challenge3.lean`: a finite initial segment. -/
def conversationPrefix (z : Conversation) (n : ℕ) : List (ℕ × Bool) :=
  (List.range n).map z
/-- Copied from `Challenge3.lean`: verification with certainty. -/
def ConversationVerifiesWithCertainty (M : List (ℕ × Bool) → Bool)
    (H : Set Conversation) : Prop :=
  ∀ z, z ∈ H ↔ ∃ n, M (conversationPrefix z n) = true
/-- Copied from `Challenge3.lean`: verification in the limit. -/
def ConversationVerifiesInLimit (M : List (ℕ × Bool) → Bool)
    (H : Set Conversation) : Prop :=
  ∀ z, z ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (conversationPrefix z n) = true

/-- A question–answer pair as one number. Auxiliary definition of the refutation. -/
def pairCode (p : ℕ × Bool) : ℕ := bif p.2 then 2 * p.1 + 1 else 2 * p.1
/-- The inverse of `pairCode`. Auxiliary definition of the refutation. -/
def pairDecode (n : ℕ) : ℕ × Bool := (n / 2, decide (n % 2 = 1))

/-- `pairCode` is computable. Auxiliary lemma of the refutation. -/
theorem primrec_pairCode : Primrec pairCode :=
  Primrec.cond Primrec.snd (Primrec.nat_double_succ.comp Primrec.fst)
    (Primrec.nat_double.comp Primrec.fst)

#print axioms Frozen3.primrec_pairCode

/-- Auxiliary lemma of the refutation. -/
theorem pairCode_pairDecode (n : ℕ) : pairCode (pairDecode n) = n := by
  unfold pairCode pairDecode
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

#print axioms Frozen3.pairCode_pairDecode

/-- Auxiliary lemma of the refutation. -/
theorem pairDecode_pairCode (p : ℕ × Bool) : pairDecode (pairCode p) = p := by
  obtain ⟨a, b⟩ := p
  cases b
  · simp [pairCode, pairDecode]
  · simp [pairCode, pairDecode]; omega

#print axioms Frozen3.pairDecode_pairCode

/-- The statement of `spec_17_thm9` is false. Counterexample: the hypothesis that admits only the
behaviour of Proposition 13, written as a sequence of question–answer pairs.

Label: consequence of a known result (Moschovakis (2009), 3E.16; here `prop13_refutableP`). -/
theorem spec_17_thm9_false : ¬ ∀ (H : Set Conversation) (_hne : H.Nonempty)
    (_hexcludes : ∀ z, z ∈ H → ¬ Computable z)
    (_htestable : (∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesInLimit M H) ∨
      (∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesWithCertainty M Hᶜ)),
    Cardinal.continuum ≤ Cardinal.mk H ∧
    (∀ H' : Set Conversation, H'.Nonempty →
      (∀ z, z ∈ H' → ¬ Computable z) → Cardinal.mk H' < Cardinal.continuum →
      (¬ ∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesInLimit M H') ∧
      (¬ ∃ M : List (ℕ × Bool) → Bool, Computable M ∧
        ConversationVerifiesWithCertainty M H'ᶜ)) := by
  intro h
  obtain ⟨y, hyH⟩ : ∃ y, SentEnum.H5P sentEnumStd = {y} := ⟨_, SentEnum.H5P_eq_singleton sentEnumStd⟩
  have hnc : ¬ Computable y := SentEnum.prop13_excludesP sentEnumStd _ (hyH ▸ mem_singleton _)
  obtain ⟨M, hM, hMH⟩ := hyH ▸ SentEnum.prop13_refutableP sentEnumStd
  let z : Conversation := fun n => pairDecode (y n)
  have hz : ∀ w : Conversation, w = z ↔ (fun n => pairCode (w n)) = y := by
    intro w
    constructor
    · rintro rfl; funext n; exact pairCode_pairDecode _
    · intro e; funext n
      change w n = pairDecode (y n)
      rw [← congrFun e n]; exact (pairDecode_pairCode _).symm
  have hzc : ¬ Computable z := fun hc => hnc <| by
    rw [← (hz z).1 rfl]; exact primrec_pairCode.to_comp.comp hc
  have := (h {z} (singleton_nonempty _) (by rintro w rfl; exact hzc)
    (Or.inr ⟨fun l => M (l.map pairCode), ?_, ?_⟩)).1
  · rw [Cardinal.mk_singleton] at this
    exact absurd (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum) (not_lt.2 this)
  · exact hM.comp (Primrec.list_map Primrec.id (primrec_pairCode.comp Primrec.snd).to₂).to_comp
  · intro w
    have hw := hMH (fun n => pairCode (w n))
    have hp : ∀ n, (conversationPrefix w n).map pairCode = prefN (fun n => pairCode (w n)) n := by
      intro n; simp only [conversationPrefix, prefN, List.map_map]
      apply List.ext_getElem <;> simp
    simp only [hp]
    rw [← hw, mem_compl_iff, mem_singleton_iff, mem_singleton_iff, hz w]

#print axioms Frozen3.spec_17_thm9_false

end Frozen3
