import NonVacuity2b

/-! Deliberately wrong variant of `spec_4a`: the coin need not be fair.
The variant is false (`Negative2b.n03_spec_4a`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_4a (μ : Measure Behaviour) (hfair : IsProbabilityMeasure μ) :
    μ {r : Behaviour | ¬ Computable r} = 1 := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n03_spec_4a : ¬ type_of% @spec_4a := by
  intro h
  have h := h (Measure.dirac fun _ => false) inferInstance
  have h0 : Measure.dirac (fun _ : ℕ => false) {r : Behaviour | ¬ Computable r} = 0 :=
    measure_mono_null (t := {fun _ : ℕ => false}ᶜ)
      (fun r hr e => hr (by rw [Set.mem_singleton_iff.1 e]; exact Computable.const false)) (by simp)
  rw [h0] at h
  exact zero_ne_one h

#print axioms Negative2b.n03_spec_4a
