import NegativeLemmas

/-! Deliberately wrong variant of `spec_14`: "hyperarithmetical" is replaced by "computable".
The variant is false (`Negative.n06_spec_14`), and Comparator must reject it. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- Wrong on purpose. -/
theorem spec_14 (f : ℕ → ℕ) :
    HasEffectivelyRefutableWitnessFormat f ↔ Computable f := by
  sorry

/-- The variant is false. -/
theorem Negative.n06_spec_14 : ¬ type_of% @spec_14 := by
  intro h
  have hc := (h _).1 ((Bridge.spec_hasFormat_iff _).2 (thm14_iff.1 (hyperarithmetic_of_format
    prop13_format.1 (sigma11Cl_of_refutable prop13_format.2))))
  exact chiTA_not_computable (((Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp.comp hc).of_eq
    fun n => by cases h : chiTA n <;> simp)

#print axioms Negative.n06_spec_14
