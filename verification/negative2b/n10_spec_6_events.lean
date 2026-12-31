import NonVacuity2b

/-! Deliberately wrong variant of `spec_6_events`: A may be any finite set of strings.
The variant is false (`Negative2b.n10_spec_6_events`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_6_events (μ ν : ConsistentBinaryLaw) (n : ℕ)
    (ε : ℝ) (A : Finset (List Bool))
    (hTV : totalVariationPrefix μ ν n ≤ ε) :
    |PrefixEventProbability μ A - PrefixEventProbability ν A| ≤ ε := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n10_spec_6_events : ¬ type_of% @spec_6_events := by
  intro h
  have h := h _ _ 0 0 {[true]} NonVacuity2b.totalVariation_examples.1.le
  simp [PrefixEventProbability, NonVacuity2b.firstLaw] at h
  norm_num at h

#print axioms Negative2b.n10_spec_6_events
