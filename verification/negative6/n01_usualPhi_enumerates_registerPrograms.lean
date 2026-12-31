import NonVacuity6

/-! Deliberately wrong variant of `usualPhi_enumerates_registerPrograms`: the value is not compared. The variant is
false (`Negative6.n01_usualPhi_enumerates_registerPrograms`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.usualPhi_enumerates_registerPrograms (P : RegisterProgram) :
    ∃ e, ∀ n v, PhiComputes e n v ↔
      ∃ fuel state,
        runRegisterMachineFuel (fun _ => some 0) fuel P
          (initialRegisterMachineState [] n) = some state := by
  sorry

/-- The variant is false: then the program `halt` would have every number as its value. -/
theorem Negative6.n01_usualPhi_enumerates_registerPrograms : ¬ type_of% @Part6.usualPhi_enumerates_registerPrograms := by
  intro h
  obtain ⟨e, he⟩ := h [.halt]
  have h1 : ∀ v, PhiComputes e 0 v := fun v => (he 0 v).2 ⟨1, _, rfl⟩
  exact absurd (Machine6.phi_unique (h1 0) (h1 1)) (by omega)

#print axioms Negative6.n01_usualPhi_enumerates_registerPrograms
