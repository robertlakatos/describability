import NonVacuity2b

/-! Deliberately wrong variant of `randomMachineOutputEvent_measurable`: the event is said to be closed instead of measurable.
The variant is false (`Negative2b.n01_randomMachineOutputEvent_measurable`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem randomMachineOutputEvent_measurable (Φ : RandomBinaryMachine)
    (x : Behaviour) : IsClosed (RandomMachineOutputEvent Φ x) := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n01_randomMachineOutputEvent_measurable : ¬ type_of% @randomMachineOutputEvent_measurable := by
  intro h
  have h := h NonVacuity2b.waiting fun _ => true
  rw [NonVacuity2b.waiting_event] at h
  obtain ⟨M, hM⟩ := (Bridge.spec_verifiableWithCertainty_iff _).2
    ((Describability.CantorSpace.surelyVerifiable_iff_isOpen _).2 h.isOpen_compl)
  obtain ⟨n, hn⟩ := (hM fun _ => false).1 (by simp)
  rw [← NonVacuity2b.prefix_late n] at hn
  exact (hM _).2 ⟨n, hn⟩ ⟨n, by simp⟩

#print axioms Negative2b.n01_randomMachineOutputEvent_measurable
