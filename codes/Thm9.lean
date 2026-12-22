import Describability.Lemma8

/-!
# Theorem 9 and Corollary 10 in full (computability) form

The effective testing notions of Section 2.4 (computable method, `M : List Bool → Bool`,
`true` = "yes"), Lemma 7 (decomposition into Π⁰₁ classes), Lemma 8 (`lemma8`) and the
topological core of Theorem 9 (`thm9_core'`) together yield Theorem 9.
-/

open Set PiNat

namespace Describability.CantorSpace

/-- Effectively surely verifiable: some computable `M` says "yes" at some point exactly when
`ω ∈ H`. -/
def EffSurelyVerifiable (H : Set Cantor) : Prop :=
  ∃ M : List Bool → Bool, Computable M ∧ ∀ ω, ω ∈ H ↔ ∃ n, M (pref ω n) = true

/-- Effectively surely refutable: its complement is effectively surely verifiable. -/
def EffSurelyRefutable (H : Set Cantor) : Prop := EffSurelyVerifiable Hᶜ

/-- Effectively verifiable in the limit: some computable `M` says "yes" from some time on forever
exactly when `ω ∈ H`. -/
def EffLimitVerifiable (H : Set Cantor) : Prop :=
  ∃ M : List Bool → Bool, Computable M ∧ ∀ ω, ω ∈ H ↔ ∃ s, ∀ t ≥ s, M (pref ω t) = true

/-- `H` excludes all machines: it has no computable element (H ∩ K = ∅). -/
def ExcludesMachines (H : Set Cantor) : Prop := ∀ ω ∈ H, ¬ Computable ω

-- Auxiliary lemma for Theorem 9 and Corollary 10; no separate counterpart in the paper (formalization tool).
theorem isClosed_C (B : List Bool → Bool) : IsClosed (C B) := by
  have : C B = ⋂ n, {ω : Cantor | B (pref ω n) = true} := by ext ω; simp [C]
  rw [this]
  exact isClosed_iInter fun n => isClosed_pref n (fun l => B l = true)

#print axioms Describability.CantorSpace.isClosed_C

/-- Theorem 9 for Π⁰₁ classes: a nonempty Π⁰₁ class without computable elements has the
cardinality of the continuum (Lemma 8 + topological core). -/
theorem thm9_pi01 (B : List Bool → Bool) (hB : Computable B) (hne : (C B).Nonempty)
    (hK : ExcludesMachines (C B)) : Cardinal.mk (C B) = Cardinal.continuum :=
  thm9_core' (C B) (isClosed_C B) hne fun x hx n hn => hK x hx (lemma8 B hB x hx n hn)

#print axioms Describability.CantorSpace.thm9_pi01

-- Auxiliary lemma for Theorem 9 and Corollary 10; no separate counterpart in the paper (formalization tool).
theorem mk_le_continuum (H : Set Cantor) : Cardinal.mk H ≤ Cardinal.continuum :=
  mk_cantor ▸ Cardinal.mk_set_le H

#print axioms Describability.CantorSpace.mk_le_continuum

/-- In the paper: Lemma 7(b). An effectively surely refutable hypothesis is a Π⁰₁ class. -/
theorem lemma7b {H : Set Cantor} (hH : EffSurelyRefutable H) :
    ∃ B : List Bool → Bool, Computable B ∧ H = C B := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine ⟨fun l => !M l, (Primrec.dom_bool _).to_comp.comp hM, ?_⟩
  ext ω
  have := hMH ω
  simp only [mem_compl_iff] at this
  simp only [C, mem_ofPred_eq, Bool.not_eq_true']
  constructor
  · intro hω n
    by_contra h
    exact (this.2 ⟨n, by simpa using h⟩) hω
  · intro h
    by_contra hω
    obtain ⟨n, hn⟩ := this.1 hω
    simp [h n] at hn

#print axioms Describability.CantorSpace.lemma7b

/-- In the paper: Lemma 7(a). An effectively verifiable-in-the-limit hypothesis is a union of Π⁰₁
classes: `H = ⋃ₛ Cₛ`, where `Cₛ = {ω | ∀ t ≥ s, M(ω↾t) = yes}`. -/
theorem lemma7a {H : Set Cantor} (hH : EffLimitVerifiable H) :
    ∃ Bs : ℕ → List Bool → Bool, (∀ s, Computable (Bs s)) ∧ H = ⋃ s, C (Bs s) := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine ⟨fun s l => cond (decide (s ≤ l.length)) (M l) true, fun s => ?_, ?_⟩
  · exact Computable.cond
      ((Primrec.nat_le.decide.comp (Primrec.const s) Primrec.list_length).to_comp) hM
      (Computable.const true)
  · ext ω
    rw [hMH ω]
    simp only [mem_iUnion, C, mem_ofPred_eq, length_pref]
    refine exists_congr fun s => forall_congr' fun t => ?_
    by_cases h : s ≤ t <;> simp [h]

#print axioms Describability.CantorSpace.lemma7a

/-- In the paper: Theorem 9, first statement. A nonempty hypothesis that excludes all machines and
is effectively verifiable in the limit contains continuum many behaviours. -/
theorem thm9_limit {H : Set Cantor} (hH : EffLimitVerifiable H) (hne : H.Nonempty)
    (hK : ExcludesMachines H) : Cardinal.mk H = Cardinal.continuum := by
  obtain ⟨Bs, hBs, rfl⟩ := lemma7a hH
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨s, hs⟩ := mem_iUnion.1 hω
  have hsub : C (Bs s) ⊆ ⋃ s, C (Bs s) := subset_iUnion (fun s => C (Bs s)) s
  have h := thm9_pi01 (Bs s) (hBs s) ⟨ω, hs⟩ fun x hx => hK x (hsub hx)
  refine le_antisymm (mk_le_continuum _) ?_
  rw [← h]
  exact Cardinal.mk_le_mk_of_subset hsub

#print axioms Describability.CantorSpace.thm9_limit

/-- In the paper: Theorem 9, second statement. A nonempty hypothesis that excludes all machines and
is effectively surely refutable contains continuum many behaviours. -/
theorem thm9_refutable {H : Set Cantor} (hH : EffSurelyRefutable H) (hne : H.Nonempty)
    (hK : ExcludesMachines H) : Cardinal.mk H = Cardinal.continuum := by
  obtain ⟨B, hB, rfl⟩ := lemma7b hH
  exact thm9_pi01 B hB hne hK

#print axioms Describability.CantorSpace.thm9_refutable

/-- In the paper: Corollary 10. If a nonempty hypothesis that excludes all machines allows fewer
than continuum many behaviours, then it is effectively neither verifiable in the limit nor surely
refutable. -/
theorem cor10 {H : Set Cantor} (hne : H.Nonempty) (hK : ExcludesMachines H)
    (hlt : Cardinal.mk H < Cardinal.continuum) :
    ¬ EffLimitVerifiable H ∧ ¬ EffSurelyRefutable H :=
  ⟨fun h => hlt.ne (thm9_limit h hne hK), fun h => hlt.ne (thm9_refutable h hne hK)⟩

#print axioms Describability.CantorSpace.cor10

/-- In the paper: Corollary 10, special case (KK_f): a hypothesis prescribing a single
non-computable behaviour is effectively neither verifiable in the limit nor surely refutable.
(In the paper KK_f = {the sequence of correct values of f}; here `f` is represented directly by
the sequence `χ`.) -/
theorem cor10_singleton (χ : Cantor) (hχ : ¬ Computable χ) :
    ¬ EffLimitVerifiable {χ} ∧ ¬ EffSurelyRefutable {χ} := by
  refine cor10 (singleton_nonempty χ) (fun ω hω => by rw [mem_singleton_iff.1 hω]; exact hχ) ?_
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum

#print axioms Describability.CantorSpace.cor10_singleton

end Describability.CantorSpace

