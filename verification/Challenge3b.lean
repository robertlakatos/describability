import Challenge3

open MeasureTheory
open scoped ENNReal
open Classical

/-! Remaining memory-witness and oracle statements from the feedback list. -/

/-- “For respondents that answer with natural numbers, f has a memory witness
format whose H is refuted with certainty by a computable judge.” (Paragraph after
Theorem 17, §B.17, revised wording) -/
theorem spec_17_thm14 (f : ℕ → ℕ) :
    (HasMemoryRefutableWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasMemoryLimitWitnessFormat f ↔ Hyperarithmetical f) := by
  sorry

/-- “Refutable with certainty relative to x for natural-number respondents.”
(Proposition 18(e), §B.18) -/
def RelNatRefutableWithCertainty (x : NatBehaviour)
    (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, OracleComputableFrom x M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true

/-- “The behaviour y* of Proposition 13 is refutable with certainty for every x,
although it is not computable.” (Proposition 18(e), §B.18) -/
theorem spec_18e (E : ArithmeticEnumeration) :
    ¬ Computable (CanonicalTarskiBehaviour E) ∧
    ∀ x : NatBehaviour, RelNatRefutableWithCertainty x (H5 E) := by
  sorry
