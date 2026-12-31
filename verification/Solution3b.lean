import Bridge3bProofs

/-!
# The specified statements of `Challenge3b.lean`, proved

The statements are word for word those of `Challenge3b.lean`; its definitions are copied in
`Bridge3b.lean`.

`spec_18d_O` has no solution here: it speaks about every `PartialComputableIndexing`, and no such
object exists (`NonVacuity2c.lean`), so it would be proved without saying anything about Kleene's O.
-/

open MeasureTheory
open scoped ENNReal

/-- “For respondents that answer with natural numbers, f has a memory witness
format whose H is refuted with certainty by a computable judge.” (Paragraph after
Theorem 17, §B.17, revised wording) -/
theorem spec_17_thm14 (f : ℕ → ℕ) :
    (HasMemoryRefutableWitnessFormat f ↔ Hyperarithmetical f) ∧
    (HasMemoryLimitWitnessFormat f ↔ Hyperarithmetical f) := by
  exact ⟨Bridge3b.spec_memoryRefutable_iff f, Bridge3b.spec_memoryLimit_iff f⟩

#print axioms spec_17_thm14

/-- “The behaviour y* of Proposition 13 is refutable with certainty for every x,
although it is not computable.” (Proposition 18(e), §B.18) -/
theorem spec_18e (E : ArithmeticEnumeration) :
    ¬ Computable (CanonicalTarskiBehaviour E) ∧
    ∀ x : NatBehaviour, RelNatRefutableWithCertainty x (H5 E) := by
  exact ⟨Bridge2c.canonical_not_computable E, Bridge3b.relNatRefutable_H5 E⟩

#print axioms spec_18e
