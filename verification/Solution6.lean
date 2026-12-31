import Bridge6Berry

/-!
# The statements of `Challenge6.lean`, proved

`Challenge6.lean` as received does not compile: five terms `{state with …}` are broken over lines in a way that Lean
does not read, and `List.get?` no longer exists. So Comparator cannot be run on it. The statements here are word for
word those of the file, and the definitions (`Bridge6.lean`, `Bridge6KC.lean`) differ from it only in these two points.
The proof of Theorem 3 is in `Bridge6Berry.lean`.
-/

open MeasureTheory
open scoped ENNReal

namespace Part6

/-- “φ₀, φ₁, … is the usual enumeration of the partial computable functions.” (Appendix A.8; a fixed Gödel numbering by register programs) -/
theorem usualPhi_enumerates_registerPrograms (P : RegisterProgram) :
    ∃ e, ∀ n v, PhiComputes e n v ↔
      ∃ fuel state,
        runRegisterMachineFuel (fun _ => some 0) fuel P
          (initialRegisterMachineState [] n) = some state ∧ state.registers 0 = v :=
  ⟨Encodable.encode P, fun n v => by rw [PhiComputes, Machine6.programAt_encode]⟩

#print axioms Part6.usualPhi_enumerates_registerPrograms

/-- “The fixed universal machine imitates every machine, with an additive program-length overhead depending only on the simulated machine.” (Appendix A.8) -/
theorem universalBinaryMachine_simulates (P : RegisterProgram) (input : BinaryProgram) :
    ∀ fuel, universalBinaryMachine (encodeUniversalBinaryProgram P input) fuel =
      (runRegisterMachineFuel (fun _ => some 0) fuel P
        (initialRegisterMachineState input 0)).map RegisterMachineState.output :=
  Machine6.simulates P input

#print axioms Part6.universalBinaryMachine_simulates

/-- “The universal description has the simulated input length plus a constant depending only on the simulated machine.” (Appendix A.8) -/
theorem universalBinaryProgram_length (P : RegisterProgram) (input : BinaryProgram) :
    (encodeUniversalBinaryProgram P input).length =
      input.length + Encodable.encode P + 1 :=
  Bridge6.length_encode P input

#print axioms Part6.universalBinaryProgram_length

/-- “There exists a formal system F of the kind described in Theorem 3.” (Theorem 3, B.3) -/
theorem nonempty_ComplexityFormalSystem : Nonempty ComplexityFormalSystem :=
  ⟨{ provesGreater := fun _ _ => False
     theoremEnumerator := fun _ => none
     enumerator_computable := Computable.const _
     enumerates := fun _ _ => by simp
     sound := fun _ _ h => h.elim }⟩

#print axioms Part6.nonempty_ComplexityFormalSystem

/-- “For every formal system F there is a constant c_F such that F proves KC(x)>c_F for no specific finite sequence x.” (Theorem 3, B.3) -/
theorem spec_3 (F : ComplexityFormalSystem) :
    ∃ c : ℕ, ∀ x : List Bool, ¬ F.provesGreater x c :=
  Bridge6.berry F

#print axioms Part6.spec_3

/-- “In particular, F proves of no observed data ω↾n that producing them requires a program longer than c_F bits.” (Theorem 3, B.3) -/
theorem spec_3_data (F : ComplexityFormalSystem) :
    ∃ c : ℕ, ∀ ω : Behaviour, ∀ n : ℕ,
      ¬ F.provesGreater (boolPrefix ω n) c := by
  obtain ⟨c, hc⟩ := spec_3 F
  exact ⟨c, fun ω n => hc _⟩

#print axioms Part6.spec_3_data

end Part6
