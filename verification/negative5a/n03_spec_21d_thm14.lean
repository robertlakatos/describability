import NonVacuity5a

/-! Deliberately wrong variant of `spec_21d_thm14`: "hyperarithmetical" is replaced by "computable". The variant is
false (`Negative5a.n03_spec_21d_thm14`), and Comparator must reject it. -/

open MeasureTheory
open Describability

/-- Wrong on purpose. -/
theorem Part5.spec_21d_thm14 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → ℕ) :
    HasRandomizedNatLimitWitnessFormat μ f ↔ Computable f := by
  sorry

/-- The variant is false: the characteristic function of true arithmetic has a format. -/
theorem Negative5a.n03_spec_21d_thm14 : ¬ type_of% @Part5.spec_21d_thm14 := by
  intro h
  have hc := (h _ Negative.fair _).1 ((NonVacuity4b.limitFormat_iff _).2 ((Bridge.spec_hyperarithmetical_iff _).2
    (hyperarithmetic_of_format prop13_format.1 (sigma11Cl_of_refutable prop13_format.2))))
  exact chiTA_not_computable (((Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp.comp hc).of_eq
    fun n => by cases h : chiTA n <;> simp)

#print axioms Negative5a.n03_spec_21d_thm14
