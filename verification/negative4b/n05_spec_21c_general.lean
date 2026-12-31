import NonVacuity4b

/-! Deliberately wrong variant of `spec_21c_general`: the hypotheses are verifiable in the limit, not only intersections of such.
The variant is false (`Negative4b.n05_spec_21c_general`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (Cantor coin half)
open Describability.RandomJudge

/-- Wrong on purpose. -/
theorem spec_21c_general (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) :
    HasProbabilityOneRandomizedVerifier μ H ↔
      ∃ M : Method, VerifiesInLimit M H := by
  sorry

/-- The variant is false. -/
theorem Negative4b.n05_spec_21c_general : ¬ type_of% @spec_21c_general := by
  intro h
  exact notK_not_limit ((Bridge.spec_verifiableInLimit_iff Kᶜ).1
    ((h _ Negative.fair Kᶜ).1 NonVacuity4b.probabilityOneVerifier_examples.1))

#print axioms Negative4b.n05_spec_21c_general
