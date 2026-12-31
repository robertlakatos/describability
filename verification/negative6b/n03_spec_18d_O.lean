import NonVacuity6b

/-! Deliberately wrong variant of `spec_18d_O`: every oracle is suitable. The variant is
false (`Negative6b.n03_spec_18d_O`), and Comparator must reject it. -/

open Part6
open Describability

/-- Wrong on purpose. -/
theorem Part6.spec_18d_O :
    ∀ x : NatBehaviour,
      HasRelRefutableWitnessFormat x Part6.KleeneOCharacteristic ∧
      HasRelLimitWitnessFormat x Part6.KleeneOCharacteristic := by
  sorry

/-- The variant is false: the oracle 0 is of no use. -/
theorem Negative6b.n03_spec_18d_O : ¬ type_of% @Part6.spec_18d_O := by
  intro h
  have h1 := (Bridge3.rel_format_refutable_iff _ _).1 ((Bridge3.relRefutableFormat_iff _ _).1 (h fun _ => 0).1)
  rw [Oracle.hyperarithmeticIn_computable (Computable.const 0), ← Bridge.spec_hyperarithmetical_iff] at h1
  exact Bridge6.complete_not_hyp Bridge6.complete_O (fun n => by
    unfold Part6.KleeneOCharacteristic; split_ifs with h <;> simp [h]) h1

#print axioms Negative6b.n03_spec_18d_O
