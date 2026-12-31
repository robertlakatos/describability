import Bridge6Numbering
import NonVacuity2c

/-!
# Corollary 15 for the W and the O of `Challenge6.lean`

Both sets reduce to the corresponding set of the repository and back, by the translations of `Bridge6Numbering`. So they
are Π¹₁-complete, and everything else in the corollary follows from completeness.
-/

open Part6
open Nat.Partrec (Code)

namespace Bridge6

/-- A set that reduces to a Π¹₁-complete set and to which that set reduces is Π¹₁-complete. -/
theorem complete_of_reduces {A B : Set ℕ} (hB : Pi11Complete B) (h1 : ComputableManyOneReduces A B)
    (h2 : ComputableManyOneReduces B A) : Pi11Complete A := by
  obtain ⟨f, hf, h1⟩ := h1
  obtain ⟨g, hg, h2⟩ := h2
  refine ⟨(Bridge.spec_sigma11_iff _).2 ?_, fun C hC => ?_⟩
  · have := Describability.sigma11_preimage f hf ((Bridge.spec_sigma11_iff _).1 hB.1)
    convert this using 1
    ext n
    exact not_congr (h1 n)
  · obtain ⟨k, hk, h⟩ := hB.2 C hC
    exact ⟨fun n => g (k n), hg.comp hk, fun n => (h n).trans (h2 _)⟩

#print axioms Bridge6.complete_of_reduces

/-- A Π¹₁-complete set is not Σ¹₁. -/
theorem complete_not_sigma11 {A : Set ℕ} (hA : Pi11Complete A) : ¬ Sigma11Definable A := by
  intro h
  obtain ⟨g, hg, hr⟩ := hA.2 _ NonVacuity2c.pi11Complete_examples.1.1
  refine Describability.not_sigma11_W ?_
  convert Describability.sigma11_preimage g hg ((Bridge.spec_sigma11_iff _).1 h) using 1
  ext n
  exact hr n

#print axioms Bridge6.complete_not_sigma11

/-- The characteristic function of a Π¹₁-complete set is not hyperarithmetical. -/
theorem complete_not_hyp {A : Set ℕ} (hA : Pi11Complete A) {χ : ℕ → ℕ} (hχ : ∀ n, χ n = 1 ↔ n ∈ A) :
    ¬ Hyperarithmetical χ := by
  intro h
  refine complete_not_sigma11 hA ((Bridge.spec_sigma11_iff _).2 ?_)
  convert Describability.sigma11_preimage (fun n : ℕ => (n, 1)) (Computable.pair Computable.id (Computable.const 1))
    ((Bridge.spec_hyperarithmetical_iff χ).1 h).1 using 1
  ext n
  exact (hχ n).symm

#print axioms Bridge6.complete_not_hyp

/-- All the statements of Corollary 15 hold for every Π¹₁-complete set. -/
theorem cor15_of_complete {A : Set ℕ} (hA : Pi11Complete A) {χ : ℕ → ℕ} (hχ : ∀ n, χ n = 1 ↔ n ∈ A) :
    Pi11Complete A ∧ ¬ Sigma11Definable A ∧ ¬ Delta11Definable A ∧ ¬ Hyperarithmetical χ ∧
      ¬ HasEffectivelyRefutableWitnessFormat χ ∧ ¬ HasEffectivelyLimitWitnessFormat χ :=
  ⟨hA, complete_not_sigma11 hA, fun h => complete_not_sigma11 hA h.1, complete_not_hyp hA hχ,
    fun h => complete_not_hyp hA hχ ((Bridge2c.spec_refutableFormat_iff χ).1 h),
    fun h => complete_not_hyp hA hχ ((Bridge2c.spec_limitFormat_iff χ).1 h)⟩

#print axioms Bridge6.cor15_of_complete

/-- W of the specification is Π¹₁-complete. -/
theorem complete_W : Pi11Complete Part6.W := by
  obtain ⟨u, hu, -, h1⟩ := Machine6.exists_toCode
  obtain ⟨t, ht, -, h2⟩ := Machine6.exists_ofCode
  exact complete_of_reduces NonVacuity2c.pi11Complete_examples.1 ⟨u, hu, fun e => Machine6.mem_W_iff (h1 e)⟩
    ⟨t, ht, fun e => (Machine6.mem_W_iff (h2 e)).symm⟩

#print axioms Bridge6.complete_W

/-- O of the specification is Π¹₁-complete. -/
theorem complete_O : Pi11Complete Part6.KleeneO := by
  obtain ⟨u, hu, -, h1⟩ := Machine6.exists_toCode
  obtain ⟨t, ht, hti, h2⟩ := Machine6.exists_ofCode
  obtain ⟨g, _, hg, hgT⟩ := Machine6.exists_translation (φ := PhiComputes) (ψ := Machine6.codeNum) hu .id
    Function.injective_id h1 fun _ _ _ => Iff.rfl
  obtain ⟨k, _, hk, hkT⟩ := Machine6.exists_translation (φ := Machine6.codeNum) (ψ := PhiComputes) .id ht hti
    (fun _ _ _ => Iff.rfl) h2
  exact complete_of_reduces NonVacuity2c.pi11Complete_examples.2.1
    ⟨g, hg, fun x => (Machine6.kleeneO_iff x).1.trans ((hgT.iff x).trans Machine6.okg_code)⟩
    ⟨k, hk, fun x => Machine6.okg_code.symm.trans ((hkT.iff x).trans (Machine6.kleeneO_iff _).1.symm)⟩

#print axioms Bridge6.complete_O

end Bridge6
