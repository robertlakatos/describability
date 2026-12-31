import NonVacuity4b

/-! Deliberately wrong variant of `spec_22_truths`: some computable method verifies the hypothesis in the limit.
The variant is false (`Negative4b.n14_spec_22_truths`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_22_truths (E : ArithmeticEnumeration) :
    EffectivelyRefutableInLimit (ExactlyTrueSentencesHypothesis E) ∧
    ¬ EffectivelyRefutableWithCertainty (ExactlyTrueSentencesHypothesis E) ∧
    ¬ EffectivelyVerifiableInLimit (ExactlyTrueSentencesHypothesis E) ∧
    (∃ M : Method, ¬ Computable M ∧
      VerifiesWithCertainty M (ExactlyTrueSentencesHypothesis E)ᶜ) ∧
    (∃ N : Method, Computable N ∧
      VerifiesInLimit N (ExactlyTrueSentencesHypothesis E)) := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n14_spec_22_truths : ¬ type_of% @spec_22_truths := by
  intro h
  obtain ⟨E⟩ := NonVacuity2.arithmeticEnumeration_nonempty
  exact Bridge4b.truth_not_limitVerifiable E (h E).2.2.2.2

#print axioms Negative4b.n14_spec_22_truths
