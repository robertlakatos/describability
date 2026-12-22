import Describability.Remarks

/-!
# Background claims of the paper (Sections 2.4, 2.5 and 4.4)

In the methodological part of the paper some facts are accompanied by a justification or a
reference; here we prove them:

* 2.4: "Surely verifiable hypotheses are, topologically, exactly the open sets of Cantor space"
  (`surelyVerifiable_iff_isOpen`), and "the topological limits apply a fortiori to effective
  methods" (`surelyVerifiable_of_eff`, `limitVerifiable_of_eff`).
* 2.5: Π⁰₁ classes are "exactly the sets of branches of computable trees" (`pi01_iff_tree`), and
  "there are nonempty Π⁰₁ classes without a computable member" (`exists_pi01_no_computable`).
* 4.4: "The proof of Lemma 7 does not use that the alphabet is finite, hence it also holds in ℕ^ℕ"
  (`lemma7a_N`, `lemma7b_N`), and "a Π⁰₁ class, i.e. the set of branches of a computable tree
  B ⊆ ℕ^{<ℕ}, is effectively surely refutable" (`effSurelyRefutableN_of_pi01`).
-/

namespace Describability

open Set

namespace CantorSpace

/-! ## 2.4: topological and effective testability -/

/-- Topologically (by an arbitrary method) verifiable in the limit. -/
def LimitVerifiable (H : Set Cantor) : Prop :=
  ∃ M : List Bool → Bool, ∀ ω, ω ∈ H ↔ ∃ s, ∀ t ≥ s, M (pref ω t) = true

-- Auxiliary lemma for Section 2.4; no separate counterpart in the paper (formalization tool).
theorem pref_eq_iff_mem_cylinder (ω z : Cantor) (n : ℕ) :
    pref z n = pref ω n ↔ z ∈ PiNat.cylinder ω n := by
  constructor
  · intro h
    rw [PiNat.mem_cylinder_iff]
    intro i hi
    have := congrArg (fun l => l.getD i false) h
    rwa [getD_pref z hi, getD_pref ω hi] at this
  · exact pref_eq_of_mem_cylinder

#print axioms Describability.CantorSpace.pref_eq_iff_mem_cylinder

open Classical in
/-- In the paper: Section 2.4, "Surely verifiable hypotheses are, topologically, exactly the open
sets of Cantor space (Kelly, 1996, Chapter 4)." Both directions. -/
theorem surelyVerifiable_iff_isOpen (H : Set Cantor) : SurelyVerifiable H ↔ IsOpen H := by
  refine ⟨isOpen_of_surelyVerifiable, fun hH => ?_⟩
  refine ⟨fun σ => decide ({z : Cantor | pref z σ.length = σ} ⊆ H), fun ω => ?_⟩
  have hlen : ∀ n, (pref ω n).length = n := fun n => by simp [pref]
  simp only [hlen, decide_eq_true_eq]
  constructor
  · intro hω
    obtain ⟨s, ⟨x, n, rfl⟩, hωs, hsH⟩ :=
      (PiNat.isTopologicalBasis_cylinders (E := fun _ => Bool)).exists_subset_of_mem_open hω hH
    refine ⟨n, fun z hz => hsH ?_⟩
    rw [PiNat.mem_cylinder_iff_eq] at hωs
    rw [← hωs]
    exact (pref_eq_iff_mem_cylinder ω z n).1 hz
  · rintro ⟨n, hn⟩
    exact hn rfl

#print axioms Describability.CantorSpace.surelyVerifiable_iff_isOpen

/-- In the paper: Section 2.4, "The topological limits apply a fortiori to effective methods":
what is effectively surely verifiable is also topologically surely verifiable. -/
theorem surelyVerifiable_of_eff {H : Set Cantor} (h : EffSurelyVerifiable H) :
    SurelyVerifiable H :=
  let ⟨M, _, hM⟩ := h; ⟨M, hM⟩

#print axioms Describability.CantorSpace.surelyVerifiable_of_eff

/-- In the paper: Section 2.4, the same in the limit. -/
theorem limitVerifiable_of_eff {H : Set Cantor} (h : EffLimitVerifiable H) :
    LimitVerifiable H :=
  let ⟨M, _, hM⟩ := h; ⟨M, hM⟩

#print axioms Describability.CantorSpace.limitVerifiable_of_eff

/-! ## 2.5: Π⁰₁ classes and trees -/

/-- Tree: a set of finite bit strings closed under initial segments. -/
def IsTree (T : List Bool → Bool) : Prop :=
  ∀ σ τ : List Bool, τ <+: σ → T σ = true → T τ = true

/-- The tree formed from the relation B: σ ∈ T if every initial segment of σ satisfies B. -/
def treeOf (B : List Bool → Bool) (σ : List Bool) : Bool :=
  (List.range (σ.length + 1)).all fun k => B (σ.take k)

-- Auxiliary lemma for Section 2.5; no separate counterpart in the paper (formalization tool).
theorem treeOf_isTree (B : List Bool → Bool) : IsTree (treeOf B) := by
  intro σ τ hτ h
  simp only [treeOf, List.all_eq_true, List.mem_range] at h ⊢
  intro k hk
  have hk' : k ≤ τ.length := by omega
  rw [List.prefix_iff_eq_take.1 hτ, List.take_take, Nat.min_eq_left hk']
  exact h k (by have := hτ.length_le; omega)

#print axioms Describability.CantorSpace.treeOf_isTree

-- Auxiliary lemma for Section 2.5; no separate counterpart in the paper (formalization tool).
theorem computable_treeOf {B : List Bool → Bool} (hB : Computable B) : Computable (treeOf B) := by
  have hr : Computable fun σ : List Bool => List.range (σ.length + 1) :=
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)).to_comp
  have hp : Computable₂ fun (σ : List Bool) (k : ℕ) => B (σ.take k) :=
    hB.comp (Primrec.list_take.comp Primrec.snd Primrec.fst).to_comp
  exact computable_list_all hr hp

#print axioms Describability.CantorSpace.computable_treeOf

-- Auxiliary lemma for Section 2.5; no separate counterpart in the paper (formalization tool).
theorem C_treeOf (B : List Bool → Bool) : C (treeOf B) = C B := by
  ext ω
  simp only [C, mem_ofPred_eq, treeOf, List.all_eq_true, List.mem_range]
  have hlen : ∀ n, (pref ω n).length = n := fun n => by simp [pref]
  constructor
  · intro h n
    have := h n n (by rw [hlen]; omega)
    rwa [take_pref ω le_rfl] at this
  · intro h n k hk
    rw [hlen] at hk
    rw [take_pref ω (by omega)]
    exact h k

#print axioms Describability.CantorSpace.C_treeOf

/-- In the paper: Section 2.5, Π⁰₁ classes are "exactly the sets of branches of computable
trees". -/
theorem pi01_iff_tree (H : Set Cantor) :
    (∃ B : List Bool → Bool, Computable B ∧ H = C B) ↔
      ∃ T : List Bool → Bool, Computable T ∧ IsTree T ∧ H = C T := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨treeOf B, computable_treeOf hB, treeOf_isTree B, (C_treeOf B).symm⟩
  · rintro ⟨T, hT, -, rfl⟩
    exact ⟨T, hT, rfl⟩

#print axioms Describability.CantorSpace.pi01_iff_tree

/-- In the paper: Section 2.5, "There are nonempty Π⁰₁ classes without a computable member
(Jockusch and Soare, 1972)." Example: H4 (the complete consistent extensions of PA). -/
theorem exists_pi01_no_computable :
    ∃ B : List Bool → Bool, Computable B ∧ (C B).Nonempty ∧ ∀ ω ∈ C B, ¬ Computable ω := by
  obtain ⟨B, hB, hEq⟩ := lemma7b H4_effSurelyRefutable
  exact ⟨B, hB, hEq ▸ H4_nonempty, hEq ▸ H4_excludes⟩

#print axioms Describability.CantorSpace.exists_pi01_no_computable

end CantorSpace

/-! ## 4.4: Lemma 7 in ℕ^ℕ, and effective refutability of Π⁰₁ classes -/

/-- Π⁰₁ class in α^ℕ: the set of "branches" of a computable relation B ⊆ α^{<ℕ}. -/
def PiZeroOneN {α : Type*} [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ B : List α → Bool, Computable B ∧ H = {y | ∀ n, B (prefN y n) = true}

/-- In the paper: Section 4.4, "Lemma 7 … also holds in ℕ^ℕ", part (b): an effectively surely
refutable H is a Π⁰₁ class (for an arbitrary encodable alphabet, hence also for ℕ). -/
theorem lemma7b_N {α : Type*} [Primcodable α] {H : Set (ℕ → α)} (hH : EffSurelyRefutableN H) :
    PiZeroOneN H := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine ⟨fun l => !M l, (Primrec.dom_bool _).to_comp.comp hM, ?_⟩
  ext y
  have := hMH y
  simp only [mem_ofPred_eq, Bool.not_eq_true']
  constructor
  · intro hy n
    by_contra h
    exact (this.2 ⟨n, by simpa using h⟩) hy
  · intro h
    by_contra hy
    obtain ⟨n, hn⟩ := this.1 hy
    simp [h n] at hn

#print axioms Describability.lemma7b_N

/-- In the paper: Section 4.4, part (a) of Lemma 7 in ℕ^ℕ: an H that is effectively verifiable in
the limit is a union of Π⁰₁ classes. -/
theorem lemma7a_N {α : Type*} [Primcodable α] {H : Set (ℕ → α)} (hH : EffLimitVerifiableN H) :
    ∃ Bs : ℕ → List α → Bool, (∀ s, Computable (Bs s)) ∧
      H = ⋃ s, {y | ∀ n, Bs s (prefN y n) = true} := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine ⟨fun s l => cond (decide (s ≤ l.length)) (M l) true, fun s => ?_, ?_⟩
  · exact Computable.cond
      ((Primrec.nat_le.decide.comp (Primrec.const s) Primrec.list_length).to_comp) hM
      (Computable.const true)
  · ext y
    simp only [mem_iUnion, mem_ofPred_eq, hMH y, length_prefN]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, fun n => ?_⟩
      by_cases h : s ≤ n
      · simp [h, hs n h]
      · simp [h]
    · rintro ⟨s, hs⟩
      refine ⟨s, fun t ht => ?_⟩
      have := hs t
      simpa [ht] using this

#print axioms Describability.lemma7a_N

/-- In the paper: Section 4.4, "Conversely, a Π⁰₁ class, i.e. the set of branches of a computable
tree B ⊆ ℕ^{<ℕ}, is effectively surely refutable: the method says »no« as soon as the observed
initial segment leaves B." -/
theorem effSurelyRefutableN_of_pi01 {α : Type*} [Primcodable α] {H : Set (ℕ → α)}
    (hH : PiZeroOneN H) : EffSurelyRefutableN H := by
  obtain ⟨B, hB, rfl⟩ := hH
  refine ⟨fun l => !B l, (Primrec.dom_bool _).to_comp.comp hB, fun y => ?_⟩
  simp only [mem_ofPred_eq, not_forall, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]

#print axioms Describability.effSurelyRefutableN_of_pi01

/-- Lemma 7(b) and its converse together: in α^ℕ the effectively surely refutable hypotheses are
exactly the Π⁰₁ classes. -/
theorem effSurelyRefutableN_iff_pi01 {α : Type*} [Primcodable α] (H : Set (ℕ → α)) :
    EffSurelyRefutableN H ↔ PiZeroOneN H :=
  ⟨lemma7b_N, effSurelyRefutableN_of_pi01⟩

#print axioms Describability.effSurelyRefutableN_iff_pi01

end Describability
