import NonVacuity2b

/-! Deliberately wrong variant of `randomMachineAbilityEvent_measurable`: the event is said to be open instead of measurable.
The variant is false (`Negative2b.n02_randomMachineAbilityEvent_measurable`), and Comparator must reject it. -/

open MeasureTheory
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem randomMachineAbilityEvent_measurable (Φ : RandomBinaryMachine)
    (f : ℕ → Bool) : IsOpen (RandomMachineAbilityEvent Φ f) := by
  sorry

/-- The variant is false. -/
theorem Negative2b.n02_randomMachineAbilityEvent_measurable : ¬ type_of% @randomMachineAbilityEvent_measurable := by
  intro h
  have h := h NonVacuity2b.copy fun _ => false
  rw [Bridge2b.abilityEvent_eq, NonVacuity2b.copy_event] at h
  obtain ⟨M, hM⟩ := (Bridge.spec_verifiableWithCertainty_iff _).2
    ((Describability.CantorSpace.surelyVerifiable_iff_isOpen _).2 h)
  obtain ⟨n, hn⟩ := (hM fun _ => false).1 rfl
  rw [← NonVacuity2b.prefix_late n] at hn
  have := congrFun (Set.mem_singleton_iff.1 ((hM _).2 ⟨n, hn⟩)) n
  simp at this

#print axioms Negative2b.n02_randomMachineAbilityEvent_measurable
