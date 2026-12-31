import NonVacuity6a

/-! Deliberately wrong variant of `spec_18c_refutable`: χ has to be computable without the oracle. The variant is false
(`Negative6a.n01_spec_18c_refutable`), and Comparator must reject it. -/

open Describability Describability.Oracle

/-- Wrong on purpose. -/
theorem Part6.spec_18c_refutable (x : NatBehaviour) (χ : Behaviour) :
    RelRefutesWithCertainty x {χ} ↔ Computable χ := by
  sorry

/-- The variant is false: an oracle from which χ can be computed is enough. -/
theorem Negative6a.n01_spec_18c_refutable : ¬ type_of% @Part6.spec_18c_refutable := by
  intro h
  obtain ⟨χ, hχ, -⟩ := Negative.exists_not_computable_ext []
  obtain ⟨x, hx⟩ := exists_oracle χ
  exact hχ ((h x χ).1 ((Bridge3.relRefutable_iff x _).2 ((singleton_refutable_iff x χ).2 hx)))

#print axioms Negative6a.n01_spec_18c_refutable
