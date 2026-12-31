import NonVacuity6

/-! Deliberately wrong variant of `universalBinaryMachine_simulates`: the simulated machine does not get its input. The variant is
false (`Negative6.n02_universalBinaryMachine_simulates`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.universalBinaryMachine_simulates (P : RegisterProgram) (input : BinaryProgram) :
    ∀ fuel, universalBinaryMachine (encodeUniversalBinaryProgram P input) fuel =
      (runRegisterMachineFuel (fun _ => some 0) fuel P
        (initialRegisterMachineState [] 0)).map RegisterMachineState.output := by
  sorry

/-- The variant is false: a program that prints the first bit of its input. -/
theorem Negative6.n02_universalBinaryMachine_simulates : ¬ type_of% @Part6.universalBinaryMachine_simulates := by
  intro h
  have h1 := h [.readInput 0 1 1, .emitRegister 1 2, .halt] [true] 3
  rw [Machine6.simulates, NonVacuity6.run_example] at h1
  have h2 : (runRegisterMachineFuel (fun _ => some 0) 3 [.readInput 0 1 1, .emitRegister 1 2, .halt]
      (initialRegisterMachineState [] 0)).map RegisterMachineState.output = some [false] := rfl
  rw [h2] at h1
  simp at h1

#print axioms Negative6.n02_universalBinaryMachine_simulates
