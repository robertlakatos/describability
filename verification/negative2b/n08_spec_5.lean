import NonVacuity2b

/-! Deliberately wrong variant of `spec_5`: “all but countably many” is reversed: the laws that cannot be described are countable.
The variant is false (`Negative2b.n08_spec_5`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_5 (L : LawDescriptionLanguage) :
    {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ ¬ DescribableInLanguage L (CoinBiasLaw p)}.Countable := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n08_spec_5 : ¬ type_of% @spec_5 := by
  intro h
  have h := h ⟨fun _ => False, fun _ _ => False⟩
  have e : {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ ¬ DescribableInLanguage ⟨fun _ => False, fun _ _ => False⟩
      (CoinBiasLaw p)} = Set.Icc 0 1 := by
    ext p; simp [DescribableInLanguage]
  rw [e] at h
  have := Cardinal.le_aleph0_iff_set_countable.2 h
  rw [Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)] at this
  exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)

#print axioms Negative2b.n08_spec_5
