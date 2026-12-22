import Mathlib

/-!
# Goal 2: topological theorems on Cantor space (`ℕ → Bool`)

The model of Section 2.2 of the paper: a behaviour is `ω : ℕ → Bool`, an observation is the
initial segment `ω↾n`. The space `ℕ → Bool` carries Mathlib's product topology (`Bool` discrete);
this is Cantor space. The basic open set `[σ]` (σ = x↾n) is given by Mathlib's
`PiNat.cylinder x n`: `{z | ∀ i < n, z i = x i}`.

This file contains the purely topological parts. The computability-theoretic complements
(Mathlib `Computable`) are in separate files: `Thm2.lean` (full form of Theorem 1, Theorem 2
for ¬K), `Lemma8.lean` (Lemma 8), `Thm9.lean` (Lemma 7, Theorem 9, Corollary 10).
-/

open Set Filter Topology PiNat

namespace Describability.CantorSpace

/-- Cantor space. -/
abbrev Cantor : Type := ℕ → Bool

/-- `ω↾n`: the first `n` bits of `ω` as a list. -/
def pref (ω : Cantor) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => ω i

/-- The set of eventually all-`false` sequences. (In the proof of Theorem 1 of the paper: "the
sequence ω↾n continued with all 0s"; all of these are computable.) -/
def D : Set Cantor := {ω | ∃ N, ∀ n ≥ N, ω n = false}

/-- `x` is an isolated point of `C` (in the topological sense): there is an open `U` with
`U ∩ C = {x}`. -/
def IsolatedIn (C : Set Cantor) (x : Cantor) : Prop :=
  ∃ U : Set Cantor, IsOpen U ∧ x ∈ U ∧ U ∩ C = {x}

/-! ## Auxiliary lemmas -/

-- Auxiliary lemma for the topological theorems on Cantor space (Theorems 1 and 2, Lemma 8, Theorem 9); no separate counterpart in the paper (formalization tool).
theorem pref_eq_of_mem_cylinder {ω z : Cantor} {n : ℕ} (h : z ∈ cylinder ω n) :
    pref z n = pref ω n := by
  simp only [pref]
  congr 1
  funext i
  exact h i i.2

#print axioms Describability.CantorSpace.pref_eq_of_mem_cylinder

/-- Every set that is decided by `ω↾n` (for a fixed `n`) is open. -/
theorem isOpen_pref (n : ℕ) (P : List Bool → Prop) : IsOpen {ω : Cantor | P (pref ω n)} := by
  rw [isOpen_iff_mem_nhds]
  intro ω hω
  refine Filter.mem_of_superset ((isOpen_cylinder _ ω n).mem_nhds (self_mem_cylinder ω n)) ?_
  intro z hz
  simpa [pref_eq_of_mem_cylinder hz] using hω

#print axioms Describability.CantorSpace.isOpen_pref

/-- The truncation of the sequence `x` after `N` (continued with all `false`) tends to `x`. -/
theorem tendsto_trunc (x : Cantor) :
    Tendsto (fun N : ℕ => fun n => if n < N then x n else false) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro n
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with N hN
  simp [hN]

#print axioms Describability.CantorSpace.tendsto_trunc

/-- `D` is dense. -/
theorem dense_D : Dense D := by
  intro x
  refine mem_closure_of_tendsto (tendsto_trunc x) (Eventually.of_forall fun N => ?_)
  exact ⟨N, fun n hn => by simp [not_lt.2 hn]⟩

#print axioms Describability.CantorSpace.dense_D

/-- `D` is countable. -/
theorem countable_D : D.Countable := by
  refine (Set.countable_range fun (l : List Bool) (n : ℕ) => l.getD n false).mono ?_
  rintro ω ⟨N, hN⟩
  refine ⟨pref ω N, funext fun n => ?_⟩
  by_cases h : n < N
  · simp [pref, List.getD_eq_getElem?_getD, h]
  · simp [pref, List.getD_eq_getElem?_getD, h, hN n (not_lt.1 h)]

#print axioms Describability.CantorSpace.countable_D

/-- No point of Cantor space is isolated: `{d}ᶜ` is dense. -/
theorem dense_compl_singleton' (d : Cantor) : Dense ({d}ᶜ : Set Cantor) := by
  intro x
  by_cases hx : x = d
  · subst hx
    have ht : Tendsto (fun N : ℕ => Function.update x N (!x N)) atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with N hN
      simp [Function.update, hN.ne]
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun N => ?_)
    intro h
    have := congrFun h N
    simp at this
  · exact subset_closure hx

#print axioms Describability.CantorSpace.dense_compl_singleton'

/-! ## Theorem 1(a) -/

/-- In the paper: Theorem 1(a), topological form (as stated in the task).
Every nonempty open set `U ⊆ ℕ → Bool` has an element that is all `false` from some point on.

Deviation: according to the paper this element is computable; here we state that it is
eventually all `false`. That such a sequence is computable is the theorem `D_subset_K` of
`Thm2.lean`; the full form is `thm1a_computable`. -/
theorem thm1a_open (U : Set Cantor) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ N, ∀ n ≥ N, x n = false := by
  obtain ⟨x, hxU, hxD⟩ := dense_D.inter_open_nonempty U hU hne
  exact ⟨x, hxU, hxD⟩

#print axioms Describability.CantorSpace.thm1a_open

/-- "Surely verifiable" (Section 2.4 of the paper, topological version, arbitrary `M`):
there is an `M` that says "yes" after finitely many steps if `ω ∈ H`, and never if `ω ∉ H`. -/
def SurelyVerifiable (H : Set Cantor) : Prop :=
  ∃ M : List Bool → Bool, ∀ ω, ω ∈ H ↔ ∃ n, M (pref ω n) = true

/-- Surely verifiable hypotheses are open (Section 2.4 of the paper: "topologically exactly the
open sets"; only one direction is needed here). -/
theorem isOpen_of_surelyVerifiable {H : Set Cantor} (hH : SurelyVerifiable H) :
    IsOpen H := by
  obtain ⟨M, hM⟩ := hH
  have : H = ⋃ n, {ω : Cantor | M (pref ω n) = true} := by
    ext ω; simp [hM]
  rw [this]
  exact isOpen_iUnion fun n => isOpen_pref n (fun l => M l = true)

#print axioms Describability.CantorSpace.isOpen_of_surelyVerifiable

/-- In the paper: Theorem 1(a), in a form closer to the paper's wording: every nonempty, surely
verifiable hypothesis `H` has an eventually all-`false` (hence computable) element. -/
theorem thm1a (H : Set Cantor) (hH : SurelyVerifiable H) (hne : H.Nonempty) :
    ∃ x ∈ H, ∃ N, ∀ n ≥ N, x n = false :=
  thm1a_open H (isOpen_of_surelyVerifiable hH) hne

#print axioms Describability.CantorSpace.thm1a

/-! ## Lemma 8, topological core -/

/-- In the paper: Lemma 8, topological core. If `x` is an isolated point of `C` (in the
topological sense), then there is an `n` with `C ∩ [x↾n] = {x}`; and conversely.

Deviations: (1) in Lemma 8 the paper defines isolatedness directly in the initial-segment form;
this theorem shows that it coincides with the topological notion. (2) Closedness of `C` is not
needed for this, so we do not assume it (a stronger statement). (3) The computability part of
the lemma ("x is computable") is the theorem `lemma8` of `Lemma8.lean`. -/
theorem lemma8_core (C : Set Cantor) {x : Cantor} (hx : x ∈ C) :
    IsolatedIn C x ↔ ∃ n, C ∩ cylinder x n = {x} := by
  constructor
  · rintro ⟨U, hU, hxU, hUC⟩
    obtain ⟨v, ⟨y, n, rfl⟩, hxv, hvU⟩ :=
      (isTopologicalBasis_cylinders fun _ : ℕ => Bool).exists_subset_of_mem_open hxU hU
    rw [← mem_cylinder_iff_eq.1 hxv] at hvU
    refine ⟨n, Subset.antisymm ?_ ?_⟩
    · intro z ⟨hzC, hzv⟩
      rw [← hUC]
      exact ⟨hvU hzv, hzC⟩
    · rintro z rfl
      exact ⟨hx, self_mem_cylinder _ _⟩
  · rintro ⟨n, hn⟩
    exact ⟨cylinder x n, isOpen_cylinder _ x n, self_mem_cylinder x n, by rw [inter_comm, hn]⟩

#print axioms Describability.CantorSpace.lemma8_core

/-! ## Theorem 9, topological core -/

-- Auxiliary lemma for the topological theorems on Cantor space (Theorems 1 and 2, Lemma 8, Theorem 9); no separate counterpart in the paper (formalization tool).
theorem preperfect_of_no_isolated {C : Set Cantor} (h : ∀ x ∈ C, ¬ IsolatedIn C x) :
    Preperfect C := by
  intro x hx
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  by_contra hne
  push Not at hne
  apply h x hx
  refine ⟨V, hV, hxV, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hzV, hzC⟩
    exact hne z ⟨hVU hzV, hzC⟩
  · rintro z rfl
    exact ⟨hxV, hx⟩

#print axioms Describability.CantorSpace.preperfect_of_no_isolated

-- Auxiliary lemma for the topological theorems on Cantor space (Theorems 1 and 2, Lemma 8, Theorem 9); no separate counterpart in the paper (formalization tool).
theorem mk_cantor : Cardinal.mk Cantor = Cardinal.continuum := by
  simp [Cantor, Cardinal.two_power_aleph0]

#print axioms Describability.CantorSpace.mk_cantor

/-- In the paper: Theorem 9, topological core. A nonempty closed `C ⊆ ℕ → Bool` without isolated
points has the cardinality of the continuum. (Mathlib: `Perfect.exists_nat_bool_injection`.)

In Theorem 9 of the paper the computability-theoretic part (Lemma 7(a): H contains a nonempty
Π⁰₁ class; Lemma 8: a Π⁰₁ class without computable elements has no isolated points) leads
here; the full theorem is in the file `Thm9.lean` (`thm9_limit`, `thm9_refutable`). -/
theorem thm9_core (C : Set Cantor) (hC : IsClosed C) (hne : C.Nonempty)
    (hiso : ∀ x ∈ C, ¬ IsolatedIn C x) : Cardinal.mk C = Cardinal.continuum := by
  have hperf : Perfect C := ⟨hC, preperfect_of_no_isolated hiso⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Cantor
  obtain ⟨f, hfC, -, hfinj⟩ := hperf.exists_nat_bool_injection hne
  apply le_antisymm
  · rw [← mk_cantor]
    exact Cardinal.mk_set_le C
  · rw [← mk_cantor]
    refine Cardinal.mk_le_of_injective (f := fun ω => (⟨f ω, hfC ⟨ω, rfl⟩⟩ : C)) ?_
    intro a b hab
    exact hfinj (congrArg Subtype.val hab)

#print axioms Describability.CantorSpace.thm9_core

/-- The topological core of Theorem 9 with the paper's initial-segment notion of isolatedness:
if `C` is closed, nonempty, and `C ∩ [x↾n] = {x}` holds for no `x ∈ C` and `n`, then `#C = 𝔠`. -/
theorem thm9_core' (C : Set Cantor) (hC : IsClosed C) (hne : C.Nonempty)
    (hiso : ∀ x ∈ C, ∀ n, C ∩ cylinder x n ≠ {x}) : Cardinal.mk C = Cardinal.continuum := by
  refine thm9_core C hC hne fun x hx hI => ?_
  obtain ⟨n, hn⟩ := (lemma8_core C hx).1 hI
  exact hiso x hx n hn

#print axioms Describability.CantorSpace.thm9_core'

/-! ## Theorem 2, abstract version -/

/-- The general topological core of Theorem 2: if `S` is countable and contains the eventually
all-`false` sequences (hence is dense), then there is no `M` (arbitrary, not necessarily
computable) that settles permanently on "yes" exactly on the sequences outside `S`.

The proof uses the Baire category theorem; the paper's diagonal construction is a direct
instance of it. -/
theorem thm2_general (S : Set Cantor) (hS : S.Countable) (hDS : D ⊆ S) :
    ¬ ∃ M : List Bool → Bool, ∀ ω : Cantor,
      (∃ N, ∀ n ≥ N, M (pref ω n) = true) ↔ ω ∉ S := by
  rintro ⟨M, hM⟩
  -- G N: there is an initial segment beyond N on which M says "no" (open, dense)
  let G : ℕ → Set Cantor := fun N => ⋃ n ≥ N, {ω | M (pref ω n) = false}
  have hGo : ∀ N, IsOpen (G N) := fun N =>
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_pref n (fun l => M l = false)
  have hSG : ∀ N, S ⊆ G N := by
    intro N d hd
    have hn : ¬ ∃ N, ∀ n ≥ N, M (pref d n) = true := fun h => (hM d).1 h hd
    push Not at hn
    obtain ⟨n, hnN, hMn⟩ := hn N
    simp only [G, mem_iUnion, mem_ofPred_eq]
    exact ⟨n, hnN, by simpa using hMn⟩
  have hGd : ∀ N, Dense (G N) := fun N => dense_D.mono (hDS.trans (hSG N))
  -- we extend the family with the open dense sets {d}ᶜ (d ∈ S)
  have : Countable S := hS.to_subtype
  let F : ℕ ⊕ S → Set Cantor := fun i => Sum.elim G (fun d => ({d.1}ᶜ : Set Cantor)) i
  have hFo : ∀ i, IsOpen (F i) := by
    rintro (N | d)
    · exact hGo N
    · exact isOpen_compl_singleton
  have hFd : ∀ i, Dense (F i) := by
    rintro (N | d)
    · exact hGd N
    · exact dense_compl_singleton' d.1
  -- Baire theorem: the intersection is dense, hence nonempty
  obtain ⟨ω, hω⟩ := (dense_iInter_of_isOpen hFo hFd).nonempty
  rw [mem_iInter] at hω
  have hωS : ω ∉ S := fun h => hω (Sum.inr ⟨ω, h⟩) rfl
  obtain ⟨N, hN⟩ := (hM ω).2 hωS
  have := hω (Sum.inl N)
  simp only [F, Sum.elim_inl, G, mem_iUnion, mem_ofPred_eq] at this
  obtain ⟨n, hnN, hMn⟩ := this
  rw [hN n hnN] at hMn
  exact Bool.noConfusion hMn

#print axioms Describability.CantorSpace.thm2_general

/-- The abstract version requested in the task: there is no `M : List Bool → Bool` that, for
every `ω`, settles permanently on `true` exactly when `ω ∉ D` (`D` = the countable, dense set of
eventually all-`false` sequences). The paper's original form (¬K) is in the file `Thm2.lean`. -/
theorem thm2_abstract :
    ¬ ∃ M : List Bool → Bool, ∀ ω : Cantor,
      (∃ N, ∀ n ≥ N, M (pref ω n) = true) ↔ ω ∉ D :=
  thm2_general D countable_D subset_rfl

#print axioms Describability.CantorSpace.thm2_abstract

end Describability.CantorSpace

