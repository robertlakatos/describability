import NonVacuity2b

/-! Deliberately wrong variant of `spec_6`: the error 0 is allowed.
The variant is false (`Negative2b.n09_spec_6`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_6 (μ : ConsistentBinaryLaw) (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ ν : ConsistentBinaryLaw, IsComputableBinaryLaw ν ∧
      totalVariationPrefix μ ν n ≤ ε := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n09_spec_6 : ¬ type_of% @spec_6 := by
  intro h
  obtain ⟨ν, hν, h⟩ := h NonVacuity2b.irrationalLaw 1 le_rfl 0 le_rfl
  refine NonVacuity2b.computable_ne ν hν ?_
  rw [totalVariationPrefix, NonVacuity2b.strings_one, Finset.sum_pair (by decide)] at h
  have h1 := abs_nonneg (NonVacuity2b.irrationalLaw.cylinder [false] - ν.cylinder [false])
  have h2 := abs_nonneg (NonVacuity2b.irrationalLaw.cylinder [true] - ν.cylinder [true])
  have h3 := abs_eq_zero.1 (le_antisymm (by linarith) h2)
  have h4 : NonVacuity2b.irrationalLaw.cylinder [true] = √2 / 2 := by
    simp [NonVacuity2b.irrationalLaw, NonVacuity2b.firstLaw]
  linarith

#print axioms Negative2b.n09_spec_6
