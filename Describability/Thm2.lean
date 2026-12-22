import Describability.Cantor

/-!
# Theorems 1 and 2 in the paper's original form (K = computable behaviours)
-/

open Set PiNat

namespace Describability.CantorSpace

/-- K: the set of computable behaviours (Section 2.3 of the paper; computability is Mathlib's
`Computable` notion). -/
def K : Set Cantor := {ω | Computable ω}

/-- K is countable (Mathlib: the computable `ℕ → ℕ` functions are countable). -/
theorem countable_K : K.Countable := by
  have hinj : Function.Injective fun ω : K =>
      (⟨fun n => (ω.1 n).toNat, (Primrec.dom_bool _).to_comp.comp ω.2⟩ :
        {f : ℕ → ℕ // Computable f}) := by
    intro a b h
    apply Subtype.ext
    funext n
    have := congrFun (congrArg Subtype.val h) n
    simp only at this
    generalize (a : Cantor) n = u at this ⊢
    generalize (b : Cantor) n = v at this ⊢
    cases u <;> cases v <;> simp_all
  exact Set.countable_coe_iff.1 hinj.countable

#print axioms Describability.CantorSpace.countable_K

/-- The eventually all-`false` sequences are computable: D ⊆ K. -/
theorem D_subset_K : D ⊆ K := by
  rintro ω ⟨N, hN⟩
  have : ω = fun n => (pref ω N).getD n false := by
    funext n
    by_cases h : n < N
    · simp [pref, List.getD_eq_getElem?_getD, h]
    · simp [pref, List.getD_eq_getElem?_getD, h, hN n (not_lt.1 h)]
  show Computable ω
  rw [this]
  exact ((Primrec.list_getD false).comp (Primrec.const _) Primrec.id).to_comp

#print axioms Describability.CantorSpace.D_subset_K

/-- In the paper: Theorem 2. The property ¬K is not even verifiable in the limit: there is no
(arbitrary, not necessarily computable) method `M` that settles permanently on "yes" exactly on
the non-computable sequences.

Deviation: the paper's proof is a diagonalization against an enumeration of programs; here it is
an application of `thm2_general` (Baire's theorem), using the countability of K and D ⊆ K. -/
theorem thm2 :
    ¬ ∃ M : List Bool → Bool, ∀ ω : Cantor,
      (∃ N, ∀ n ≥ N, M (pref ω n) = true) ↔ ω ∉ K :=
  thm2_general K countable_K D_subset_K

#print axioms Describability.CantorSpace.thm2

/-- In the paper: Theorem 1(a), full form. For every nonempty hypothesis `H` that is surely
verifiable (by an arbitrary method) there is a computable `ω′` with `ω′ ∈ H`. -/
theorem thm1a_computable (H : Set Cantor) (hH : SurelyVerifiable H) (hne : H.Nonempty) :
    ∃ x ∈ H, Computable x := by
  obtain ⟨x, hx, hD⟩ := thm1a H hH hne
  exact ⟨x, hx, D_subset_K hD⟩

#print axioms Describability.CantorSpace.thm1a_computable

/-- A nonempty open set in the Cantor space is not countable (the "there are continuum many,
but only countably many programs" step of the paper's proof of 1(b)). -/
theorem not_countable_of_isOpen (U : Set Cantor) (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ U.Countable := by
  intro hc
  obtain ⟨x, hx⟩ := hne
  obtain ⟨v, ⟨y, n, rfl⟩, hxv, hvU⟩ :=
    (isTopologicalBasis_cylinders fun _ : ℕ => Bool).exists_subset_of_mem_open hx hU
  have hcl : IsClosed (cylinder y n) := by
    rw [cylinder_eq_pi]
    exact isClosed_set_pi fun i _ => isClosed_discrete _
  have hiso : ∀ z ∈ cylinder y n, ¬ IsolatedIn (cylinder y n) z := by
    rintro z - ⟨V, hV, -, hVc⟩
    have hopen : IsOpen ({z} : Set Cantor) := hVc ▸ hV.inter (isOpen_cylinder _ y n)
    obtain ⟨w, hw1, hw2⟩ :=
      (dense_compl_singleton' z).inter_open_nonempty {z} hopen (singleton_nonempty z)
    exact hw2 hw1
  have h𝔠 := thm9_core _ hcl ⟨x, hxv⟩ hiso
  have hle : Cardinal.mk (cylinder y n) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.2 (hc.mono hvU)
  rw [h𝔠] at hle
  exact absurd hle (not_le.2 Cardinal.aleph0_lt_continuum)

#print axioms Describability.CantorSpace.not_countable_of_isOpen

/-- In the paper: Theorem 1(b). The property K is (by an arbitrary method) neither surely
verifiable nor surely refutable (surely refutable = its complement is surely verifiable). -/
theorem thm1b : ¬ SurelyVerifiable K ∧ ¬ SurelyVerifiable Kᶜ := by
  constructor
  · intro h
    exact not_countable_of_isOpen K (isOpen_of_surelyVerifiable h)
      ⟨fun _ => false, Computable.const false⟩ countable_K
  · intro h
    have hne : (Kᶜ : Set Cantor).Nonempty := by
      rw [nonempty_compl]
      intro hK
      exact not_countable_of_isOpen univ isOpen_univ univ_nonempty (hK ▸ countable_K)
    obtain ⟨x, hx, hxc⟩ := thm1a_computable Kᶜ h hne
    exact hx hxc

#print axioms Describability.CantorSpace.thm1b

/-- In the paper: Theorem 4(c), first claim. For a non-computable `χ`, the hypothesis admitting
only `χ` (KK_f) is not surely verifiable. -/
theorem thm4c_not_surelyVerifiable (χ : Cantor) (hχ : ¬ Computable χ) :
    ¬ SurelyVerifiable {χ} := by
  intro h
  obtain ⟨x, hx, hxc⟩ := thm1a_computable {χ} h (singleton_nonempty χ)
  rw [mem_singleton_iff.1 hx] at hxc
  exact hχ hxc

#print axioms Describability.CantorSpace.thm4c_not_surelyVerifiable

end Describability.CantorSpace
