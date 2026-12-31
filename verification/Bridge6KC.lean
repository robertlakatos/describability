import Bridge6Print

/-!
# KC of `Challenge6.lean`

In the specification the definition of KC refers to a statement of the same file: every string has a program. It is
proved here, with the wording of the specification, and the definitions that need it are copied word for word after it.
-/

open MeasureTheory
open scoped ENNReal

namespace Part6

/-- “Every finite binary string has a program that prints it on the fixed universal machine.” (B.3) -/
theorem exists_universal_program_for_string (x : List Bool) :
    ∃ n, ∃ p : BinaryProgram, p.length = n ∧ UniversalMachinePrints p x := by
  obtain ⟨P, hP⟩ := Machine6.exists_printer (f := fun _ => Part.some x) (Computable.const x).partrec
  exact ⟨_, _, rfl, Machine6.printed_of_run (hP 0 x (Part.mem_some x))⟩

#print axioms Part6.exists_universal_program_for_string

end Part6

open Classical

namespace Part6

/-- “KC(x) is the length of the shortest program that prints the finite bit string x on a fixed universal machine.” (Kolmogorov, 1965; B.3) -/
noncomputable def KC (x : List Bool) : ℕ :=
  Nat.find (exists_universal_program_for_string x)

/-- “Of the formal system F we use only that its theorems of the form KC(x)>m can be enumerated by a machine and are true.” (A.8) -/
structure ComplexityFormalSystem where
  provesGreater : List Bool → ℕ → Prop
  theoremEnumerator : ℕ → Option (List Bool × ℕ)
  enumerator_computable : Computable theoremEnumerator
  enumerates : ∀ x m, provesGreater x m ↔ ∃ n, theoremEnumerator n = some (x, m)
  sound : ∀ x m, provesGreater x m → m < KC x

end Part6
