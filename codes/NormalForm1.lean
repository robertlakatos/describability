import Describability.Hyp3
import Describability.Arith

/-!
# Kleene's normal form theorem, Part 1: a semantic Σ¹₁-closure toolkit

In the paper: the Σ¹₁ notion (Theorem 14(b), Corollary 15, Remark 16) refers to the Σ¹₁-formulas of
second-order arithmetic; the formalization uses Kleene's normal form as the definition
(`Sigma11`, `Sigma11Cl`). This file and `NormalForm2` prove that the two coincide
(Kleene's normal form theorem). Here the semantic toolkit is built.

**Notions.** A statement P c h (c ∈ γ a parameter, h ∈ ℕ^ℕ a function parameter) is
* *open* (`Op`) if P c h ⇔ ∃t D(c, t, h↾ℓ(c,t)) for some computable D, ℓ (Σ⁰₁ in h);
* *Σ¹₁* (`S11`) if P c h ⇔ ∃z ∀n R((c,n), h ⊕ z) for some open R, where h ⊕ z is the
  interleaving of the two functions (h at even positions, z at odd ones).
We prove that the class S11 is closed under ∧, ∨, ∃n, ∀n, ∃f, under computable substitution
of the parameters and under primitive recursive reindexing of the function parameter,
and that it gives exactly the sets in Kleene normal form (`Sigma11`, `Sigma11Cl`).
-/

namespace Describability.Normal

open Describability.CantorSpace (computable_list_all)

/-! ## Interleaving and initial segments -/

/-- h ⊕ z: h at even positions, z at odd ones. -/
def join (h z : ℕ → ℕ) (i : ℕ) : ℕ := if i % 2 = 1 then z (i / 2) else h (i / 2)

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
@[simp] theorem join_two_mul (h z : ℕ → ℕ) (i : ℕ) : join h z (2 * i) = h i := by
  simp only [join]; split_ifs <;> first | omega | congr 1; omega

#print axioms Describability.Normal.join_two_mul

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
@[simp] theorem join_two_mul_add_one (h z : ℕ → ℕ) (i : ℕ) : join h z (2 * i + 1) = z i := by
  simp only [join]; split_ifs <;> first | omega | congr 1; omega

#print axioms Describability.Normal.join_two_mul_add_one

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_ext {h z h' : ℕ → ℕ} (he : ∀ i, h' (2 * i) = h i) (ho : ∀ i, h' (2 * i + 1) = z i) :
    h' = join h z := by
  funext i
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [he, join_two_mul]
  · rw [ho, join_two_mul_add_one]

#print axioms Describability.Normal.join_ext

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_join_idx : Primrec fun i : ℕ => decide (i % 2 = 1) :=
  Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)

#print axioms Describability.Normal.primrec_join_idx

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem getD_prefN (h : ℕ → ℕ) {k j : ℕ} (hj : j < k) : (prefN h k).getD j 0 = h j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp [prefN]

#print axioms Describability.Normal.getD_prefN

/-- Reading off a reindexed initial segment: [σ(r 0), …, σ(r (L−1))]. -/
def ext (r : ℕ → ℕ) (L : ℕ) (σ : List ℕ) : List ℕ := (List.range L).map fun i => σ.getD (r i) 0

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem ext_prefN (h : ℕ → ℕ) (r : ℕ → ℕ) {L M : ℕ} (hr : ∀ i < L, r i < M) :
    ext r L (prefN h M) = prefN (fun i => h (r i)) L := by
  apply List.ext_getElem (by simp [ext])
  intro i h1 h2
  simp only [ext, List.getElem_map, List.getElem_range]
  rw [getD_prefN h (hr i (by simpa [ext] using h1))]
  simp [prefN]

#print axioms Describability.Normal.ext_prefN

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_ext {γ : Type*} [Primcodable γ] {r : γ → ℕ → ℕ} (hr : Primrec₂ r) :
    Primrec fun p : γ × ℕ × List ℕ => ext (r p.1) p.2.1 p.2.2 := by
  have hg : Primrec₂ fun (p : γ × ℕ × List ℕ) (i : ℕ) => p.2.2.getD (r p.1 i) 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) hg).of_eq
    fun p => rfl

#print axioms Describability.Normal.primrec_ext

/-- An upper bound for the values of r on the interval [0, L). -/
def bnd (r : ℕ → ℕ) (L : ℕ) : ℕ := ((List.range L).map r).foldr max 0 + 1

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

#print axioms Describability.Normal.le_foldr_max

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem lt_bnd (r : ℕ → ℕ) {L i : ℕ} (hi : i < L) : r i < bnd r L := by
  have := le_foldr_max (l := (List.range L).map r) (x := r i)
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  simp only [bnd]; omega

#print axioms Describability.Normal.lt_bnd

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_bnd {γ : Type*} [Primcodable γ] {r : γ → ℕ → ℕ} (hr : Primrec₂ r) :
    Primrec₂ fun (c : γ) (L : ℕ) => bnd (r c) L := by
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) := Primrec.nat_max
  have hl : Primrec fun p : γ × ℕ => (List.range p.2).map (r p.1) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.snd) (hr.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd)
  have hf : Primrec fun p : γ × ℕ => ((List.range p.2).map (r p.1)).foldr max 0 :=
    Primrec.list_foldr hl (Primrec.const 0)
      (hmax.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.succ.comp hf).of_eq fun p => rfl

#print axioms Describability.Normal.primrec_bnd

/-! ## Open (Σ⁰₁) statements -/

/-- P c h is open: P c h ⇔ ∃t D(c, t, h↾ℓ(c,t)). -/
def Op {γ : Type*} [Primcodable γ] (R : γ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ (ℓ : γ → ℕ → ℕ) (D : γ → ℕ → List ℕ → Bool), Computable₂ ℓ ∧
    Computable (fun p : γ × ℕ × List ℕ => D p.1 p.2.1 p.2.2) ∧
    ∀ c h, R c h ↔ ∃ t, D c t (prefN h (ℓ c t)) = true

section Op

variable {γ γ' : Type*} [Primcodable γ] [Primcodable γ']

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.of_iff {R R' : γ → (ℕ → ℕ) → Prop} (hR : Op R) (he : ∀ c h, R c h ↔ R' c h) :
    Op R' := by
  obtain ⟨ℓ, D, hℓ, hD, hs⟩ := hR
  exact ⟨ℓ, D, hℓ, hD, fun c h => (he c h).symm.trans (hs c h)⟩

#print axioms Describability.Normal.Op.of_iff

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.comp {R : γ → (ℕ → ℕ) → Prop} (hR : Op R) {f : γ' → γ} (hf : Computable f) :
    Op fun c h => R (f c) h := by
  obtain ⟨ℓ, D, hℓ, hD, hs⟩ := hR
  refine ⟨fun c t => ℓ (f c) t, fun c t σ => D (f c) t σ, hℓ.comp (hf.comp Computable.fst)
    Computable.snd, ?_, fun c h => hs (f c) h⟩
  exact hD.comp (Computable.pair (hf.comp Computable.fst) Computable.snd)

#print axioms Describability.Normal.Op.comp

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.atom {E : γ → List ℕ → Bool} (hE : Computable₂ E) {p : γ → ℕ} (hp : Computable p) :
    Op fun c h => E c (prefN h (p c)) = true :=
  ⟨fun c _ => p c, fun c _ σ => E c σ, hp.comp Computable.fst,
    hE.comp Computable.fst (Computable.snd.comp Computable.snd),
    fun c h => ⟨fun hc => ⟨0, hc⟩, fun ⟨_, hc⟩ => hc⟩⟩

#print axioms Describability.Normal.Op.atom

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.and {R₁ R₂ : γ → (ℕ → ℕ) → Prop} (h₁ : Op R₁) (h₂ : Op R₂) :
    Op fun c h => R₁ c h ∧ R₂ c h := by
  obtain ⟨ℓ₁, D₁, hℓ₁, hD₁, hs₁⟩ := h₁
  obtain ⟨ℓ₂, D₂, hℓ₂, hD₂, hs₂⟩ := h₂
  refine ⟨fun c t => max (ℓ₁ c t.unpair.1) (ℓ₂ c t.unpair.2),
    fun c t σ => D₁ c t.unpair.1 (σ.take (ℓ₁ c t.unpair.1)) &&
      D₂ c t.unpair.2 (σ.take (ℓ₂ c t.unpair.2)), ?_, ?_, fun c h => ?_⟩
  · exact (Primrec.nat_max.to_comp.comp
      (hℓ₁.comp Computable.fst (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (hℓ₂.comp Computable.fst (Computable.snd.comp (Computable.unpair.comp Computable.snd))) :)
  · have ht1 : Computable fun p : γ × ℕ × List ℕ => p.2.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd))
    have ht2 : Computable fun p : γ × ℕ × List ℕ => p.2.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd))
    have hσ : Computable fun p : γ × ℕ × List ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
    exact (hand.comp
      (hD₁.comp (Computable.pair Computable.fst (Computable.pair ht1
        (Primrec.list_take.to_comp.comp (hℓ₁.comp Computable.fst ht1) hσ))))
      (hD₂.comp (Computable.pair Computable.fst (Computable.pair ht2
        (Primrec.list_take.to_comp.comp (hℓ₂.comp Computable.fst ht2) hσ)))) :)
  · dsimp only
    rw [hs₁, hs₂]
    constructor
    · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
      refine ⟨Nat.pair t₁ t₂, ?_⟩
      simp only [Nat.unpair_pair, Bool.and_eq_true]
      rw [take_prefN _ (le_max_left _ _), take_prefN _ (le_max_right _ _)]
      exact ⟨ht₁, ht₂⟩
    · rintro ⟨t, ht⟩
      simp only [Bool.and_eq_true] at ht
      rw [take_prefN _ (le_max_left _ _), take_prefN _ (le_max_right _ _)] at ht
      exact ⟨⟨_, ht.1⟩, ⟨_, ht.2⟩⟩

#print axioms Describability.Normal.Op.and

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.or {R₁ R₂ : γ → (ℕ → ℕ) → Prop} (h₁ : Op R₁) (h₂ : Op R₂) :
    Op fun c h => R₁ c h ∨ R₂ c h := by
  obtain ⟨ℓ₁, D₁, hℓ₁, hD₁, hs₁⟩ := h₁
  obtain ⟨ℓ₂, D₂, hℓ₂, hD₂, hs₂⟩ := h₂
  refine ⟨fun c t => bif decide (t.unpair.1 = 0) then ℓ₁ c t.unpair.2 else ℓ₂ c t.unpair.2,
    fun c t σ => bif decide (t.unpair.1 = 0) then D₁ c t.unpair.2 σ else D₂ c t.unpair.2 σ,
    ?_, ?_, fun c h => ?_⟩
  · have hb : Computable fun p : γ × ℕ => decide (p.2.unpair.1 = 0) :=
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0)).to_comp
    have ht : Computable fun p : γ × ℕ => p.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    exact (Computable.cond hb (hℓ₁.comp Computable.fst ht) (hℓ₂.comp Computable.fst ht) :)
  · have hb : Computable fun p : γ × ℕ × List ℕ => decide (p.2.1.unpair.1 = 0) :=
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.fst.comp Primrec.snd))) (Primrec.const 0)).to_comp
    have ht : Computable fun p : γ × ℕ × List ℕ => p.2.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd))
    have hσ : Computable fun p : γ × ℕ × List ℕ => p.2.2 := Computable.snd.comp Computable.snd
    exact (Computable.cond hb (hD₁.comp (Computable.pair Computable.fst (Computable.pair ht hσ)))
      (hD₂.comp (Computable.pair Computable.fst (Computable.pair ht hσ))) :)
  · dsimp only
    rw [hs₁, hs₂]
    constructor
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact ⟨Nat.pair 0 t, by simpa using ht⟩
      · exact ⟨Nat.pair 1 t, by simpa using ht⟩
    · rintro ⟨t, ht⟩
      by_cases h0 : t.unpair.1 = 0
      · simp only [h0, decide_true, cond_true] at ht
        exact Or.inl ⟨_, ht⟩
      · simp only [h0, decide_false, cond_false] at ht
        exact Or.inr ⟨_, ht⟩

#print axioms Describability.Normal.Op.or

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.exists {R : γ × ℕ → (ℕ → ℕ) → Prop} (hR : Op R) :
    Op fun c h => ∃ m, R (c, m) h := by
  obtain ⟨ℓ, D, hℓ, hD, hs⟩ := hR
  refine ⟨fun c t => ℓ (c, t.unpair.1) t.unpair.2, fun c t σ => D (c, t.unpair.1) t.unpair.2 σ,
    ?_, ?_, fun c h => ?_⟩
  · exact hℓ.comp (Computable.pair Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  · have ht : Computable fun p : γ × ℕ × List ℕ => p.2.1.unpair :=
      Computable.unpair.comp (Computable.fst.comp Computable.snd)
    exact hD.comp (Computable.pair (Computable.pair Computable.fst (Computable.fst.comp ht))
      (Computable.pair (Computable.snd.comp ht) (Computable.snd.comp Computable.snd)))
  · simp only [hs]
    constructor
    · rintro ⟨m, t, ht⟩
      exact ⟨Nat.pair m t, by simpa using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, _, ht⟩

#print axioms Describability.Normal.Op.exists

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.reindex {R : γ → (ℕ → ℕ) → Prop} (hR : Op R) {r : γ → ℕ → ℕ} (hr : Primrec₂ r) :
    Op fun c h => R c (fun i => h (r c i)) := by
  obtain ⟨ℓ, D, hℓ, hD, hs⟩ := hR
  refine ⟨fun c t => bnd (r c) (ℓ c t), fun c t σ => D c t (ext (r c) (ℓ c t) σ), ?_, ?_,
    fun c h => ?_⟩
  · exact (primrec_bnd hr).to_comp.comp Computable.fst hℓ
  · have hl : Computable fun p : γ × ℕ × List ℕ => ℓ p.1 p.2.1 :=
      hℓ.comp Computable.fst (Computable.fst.comp Computable.snd)
    exact hD.comp (Computable.pair Computable.fst (Computable.pair
      (Computable.fst.comp Computable.snd) ((primrec_ext hr).to_comp.comp
        (Computable.pair Computable.fst (Computable.pair hl
          (Computable.snd.comp Computable.snd))))))
  · dsimp only
    rw [hs]
    refine exists_congr fun t => ?_
    rw [ext_prefN h (r c) fun i hi => lt_bnd (r c) hi]

#print axioms Describability.Normal.Op.reindex

end Op

/-! ## Σ¹₁ statements -/

/-- P c h is Σ¹₁: P c h ⇔ ∃z ∀n R((c,n), h ⊕ z), R open. -/
def S11 {γ : Type*} [Primcodable γ] (P : γ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ R : γ × ℕ → (ℕ → ℕ) → Prop, Op R ∧ ∀ c h, P c h ↔ ∃ z, ∀ n, R (c, n) (join h z)

section S11

variable {γ γ' : Type*} [Primcodable γ] [Primcodable γ']

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.of_iff {P P' : γ → (ℕ → ℕ) → Prop} (hP : S11 P) (he : ∀ c h, P c h ↔ P' c h) :
    S11 P' := by
  obtain ⟨R, hR, hs⟩ := hP
  exact ⟨R, hR, fun c h => (he c h).symm.trans (hs c h)⟩

#print axioms Describability.Normal.S11.of_iff

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.comp {P : γ → (ℕ → ℕ) → Prop} (hP : S11 P) {f : γ' → γ} (hf : Computable f) :
    S11 fun c h => P (f c) h := by
  obtain ⟨R, hR, hs⟩ := hP
  exact ⟨fun p h => R (f p.1, p.2) h,
    hR.comp (Computable.pair (hf.comp Computable.fst) Computable.snd), fun c h => hs (f c) h⟩

#print axioms Describability.Normal.S11.comp

/-- Reading off the even positions. -/
def rEven (i : ℕ) : ℕ := 2 * i

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.of_pi {R : γ × ℕ → (ℕ → ℕ) → Prop} (hR : Op R) :
    S11 fun c h => ∀ n, R (c, n) h := by
  refine ⟨fun p h' => R p (fun i => h' (rEven i)), hR.reindex (r := fun _ i => rEven i) ?_,
    fun c h => ?_⟩
  · exact (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).comp Primrec.snd
  · simp only [rEven, join_two_mul]
    exact ⟨fun hc => ⟨fun _ => 0, hc⟩, fun ⟨_, hc⟩ => hc⟩

#print axioms Describability.Normal.S11.of_pi

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.of_op {R : γ → (ℕ → ℕ) → Prop} (hR : Op R) : S11 R :=
  (S11.of_pi (R := fun p h => R p.1 h) (hR.comp Computable.fst)).of_iff fun _ _ =>
    ⟨fun h => h 0, fun h _ => h⟩

#print axioms Describability.Normal.S11.of_op

/-- Reindexing in the function parameter, leaving the witness part untouched. -/
def rLift (r : ℕ → ℕ) (i : ℕ) : ℕ := if i % 2 = 1 then i else 2 * r (i / 2)

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_rLift (h z : ℕ → ℕ) (r : ℕ → ℕ) :
    (fun i => join h z (rLift r i)) = join (fun i => h (r i)) z := by
  refine join_ext (fun i => ?_) (fun i => ?_)
  · simp only [rLift]; split_ifs with h1
    · omega
    · rw [join_two_mul]; congr 2; omega
  · simp only [rLift]; split_ifs with h1
    · exact join_two_mul_add_one h z i
    · omega

#print axioms Describability.Normal.join_rLift

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_rLift {r : γ → ℕ → ℕ} (hr : Primrec₂ r) :
    Primrec₂ fun (c : γ) (i : ℕ) => rLift (r c) i := by
  have hb : Primrec fun p : γ × ℕ => decide (p.2 % 2 = 1) := primrec_join_idx.comp Primrec.snd
  exact (Primrec.cond hb Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2)
    (hr.comp Primrec.fst (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).of_eq
    fun p => by simp [rLift, Bool.cond_decide]

#print axioms Describability.Normal.primrec_rLift

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.reindex {P : γ → (ℕ → ℕ) → Prop} (hP : S11 P) {r : γ → ℕ → ℕ} (hr : Primrec₂ r) :
    S11 fun c h => P c (fun i => h (r c i)) := by
  obtain ⟨R, hR, hs⟩ := hP
  refine ⟨fun p h' => R p (fun i => h' (rLift (r p.1) i)),
    hR.reindex (primrec_rLift (r := fun (p : γ × ℕ) i => r p.1 i)
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)), fun c h => ?_⟩
  dsimp only
  rw [hs]
  simp only [join_rLift]

#print axioms Describability.Normal.S11.reindex

/-- Reading off z₁ (first) resp. z₂ (second) of the witness z = z₁ ⊕ z₂ from h ⊕ z. -/
def rFst (i : ℕ) : ℕ := if i % 2 = 1 then 2 * (2 * (i / 2)) + 1 else i
/-- See `rFst`. -/
def rSnd (i : ℕ) : ℕ := if i % 2 = 1 then 2 * (2 * (i / 2) + 1) + 1 else i

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_rFst (h z : ℕ → ℕ) :
    (fun i => join h z (rFst i)) = join h (fun j => z (2 * j)) := by
  refine join_ext (fun i => ?_) (fun i => ?_)
  · simp only [rFst]; split_ifs <;> first | omega | simp
  · simp only [rFst]; split_ifs with h1
    · rw [join_two_mul_add_one]; congr 2; omega
    · omega

#print axioms Describability.Normal.join_rFst

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_rSnd (h z : ℕ → ℕ) :
    (fun i => join h z (rSnd i)) = join h (fun j => z (2 * j + 1)) := by
  refine join_ext (fun i => ?_) (fun i => ?_)
  · simp only [rSnd]; split_ifs <;> first | omega | simp
  · simp only [rSnd]; split_ifs with h1
    · rw [join_two_mul_add_one]; congr 2; omega
    · omega

#print axioms Describability.Normal.join_rSnd

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_rFst : Primrec rFst :=
  (Primrec.cond primrec_join_idx (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))))
    Primrec.id).of_eq fun i => by simp [rFst, Bool.cond_decide]

#print axioms Describability.Normal.primrec_rFst

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_rSnd : Primrec rSnd :=
  (Primrec.cond primrec_join_idx (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2))))))
    Primrec.id).of_eq fun i => by simp [rSnd, Bool.cond_decide]

#print axioms Describability.Normal.primrec_rSnd

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.ite {R₁ R₂ : γ → (ℕ → ℕ) → Prop} (h₁ : Op R₁) (h₂ : Op R₂) {q : γ → Bool}
    (hq : Computable q) : Op fun c h => (q c = true → R₁ c h) ∧ (q c = false → R₂ c h) := by
  obtain ⟨ℓ₁, D₁, hℓ₁, hD₁, hs₁⟩ := h₁
  obtain ⟨ℓ₂, D₂, hℓ₂, hD₂, hs₂⟩ := h₂
  refine ⟨fun c t => bif q c then ℓ₁ c t else ℓ₂ c t,
    fun c t σ => bif q c then D₁ c t σ else D₂ c t σ, ?_, ?_, fun c h => ?_⟩
  · exact (Computable.cond (hq.comp Computable.fst) hℓ₁ hℓ₂ :)
  · exact (Computable.cond (hq.comp Computable.fst) hD₁ hD₂ :)
  · cases hqc : q c <;> simp [hs₁, hs₂, hqc]

#print axioms Describability.Normal.Op.ite

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.and {P₁ P₂ : γ → (ℕ → ℕ) → Prop} (h₁ : S11 P₁) (h₂ : S11 P₂) :
    S11 fun c h => P₁ c h ∧ P₂ c h := by
  obtain ⟨R₁, hR₁, hs₁⟩ := h₁
  obtain ⟨R₂, hR₂, hs₂⟩ := h₂
  have hpar : Computable fun p : γ × ℕ => (p.1, p.2 / 2) :=
    Computable.pair Computable.fst (Primrec.nat_div.to_comp.comp Computable.snd
      (Computable.const 2))
  have hA := (hR₁.reindex (r := fun _ i => rFst i) (primrec_rFst.comp Primrec.snd)).comp hpar
  have hB := (hR₂.reindex (r := fun _ i => rSnd i) (primrec_rSnd.comp Primrec.snd)).comp hpar
  have hq : Computable fun p : γ × ℕ => decide (p.2 % 2 = 1) :=
    primrec_join_idx.to_comp.comp Computable.snd
  refine ⟨_, Op.ite hB hA hq, fun c h => ?_⟩
  simp only [join_rFst, join_rSnd, hs₁, hs₂]
  constructor
  · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    refine ⟨join z₁ z₂, fun n => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · simpa using hz₂ (n / 2)
    · simpa using hz₁ (n / 2)
  · rintro ⟨z, hz⟩
    refine ⟨⟨fun j => z (2 * j), fun n => ?_⟩, ⟨fun j => z (2 * j + 1), fun n => ?_⟩⟩
    · have := (hz (2 * n)).2 (by simp)
      simpa using this
    · have := (hz (2 * n + 1)).1 (by simp)
      rw [show (2 * n + 1) / 2 = n by omega] at this
      exact this

#print axioms Describability.Normal.S11.and

/-- The tail of the witness z: from h ⊕ z to h ⊕ (z ∘ succ). -/
def rTail (i : ℕ) : ℕ := if i % 2 = 1 then 2 * (i / 2 + 1) + 1 else i

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_rTail (h z : ℕ → ℕ) :
    (fun i => join h z (rTail i)) = join h (fun j => z (j + 1)) := by
  refine join_ext (fun i => ?_) (fun i => ?_)
  · simp only [rTail]; split_ifs <;> first | omega | simp
  · simp only [rTail]; split_ifs with h1
    · rw [join_two_mul_add_one]; congr 2; omega
    · omega

#print axioms Describability.Normal.join_rTail

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_rTail : Primrec rTail :=
  (Primrec.cond primrec_join_idx (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))))
    Primrec.id).of_eq fun i => by simp [rTail, Bool.cond_decide]

#print axioms Describability.Normal.primrec_rTail

/-- Prepending a number to a function. -/
def ncons (a : ℕ) (z : ℕ → ℕ) (j : ℕ) : ℕ := if j = 0 then a else z (j - 1)

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Op.headEq {γ : Type*} [Primcodable γ] {m : γ → ℕ} (hm : Computable m) :
    Op fun c h => h 1 = m c := by
  have hE : Computable₂ fun (c : γ) (σ : List ℕ) => decide (σ.getD 1 0 = m c) :=
    Primrec.eq.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp Computable.snd
      (Computable.const 1)) (hm.comp Computable.fst)
  refine (Op.atom hE (Computable.const 2)).of_iff fun c h => ?_
  rw [getD_prefN h (by norm_num)]
  simp

#print axioms Describability.Normal.Op.headEq

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.or {P₁ P₂ : γ → (ℕ → ℕ) → Prop} (h₁ : S11 P₁) (h₂ : S11 P₂) :
    S11 fun c h => P₁ c h ∨ P₂ c h := by
  obtain ⟨R₁, hR₁, hs₁⟩ := h₁
  obtain ⟨R₂, hR₂, hs₂⟩ := h₂
  have hA := Op.and (Op.headEq (γ := γ × ℕ) (Computable.const 0))
    (hR₁.reindex (r := fun _ i => rTail i) (primrec_rTail.comp Primrec.snd))
  have hB := Op.and (Op.headEq (γ := γ × ℕ) (Computable.const 1))
    (hR₂.reindex (r := fun _ i => rTail i) (primrec_rTail.comp Primrec.snd))
  have hq : Computable fun _ : γ × ℕ => true := Computable.const true
  -- R'((c,n), h') := (h' 1 = 0 ∧ R₁) ∨ (h' 1 = 1 ∧ R₂)
  refine ⟨_, Op.or hA hB, fun c h => ?_⟩
  simp only [join_rTail, hs₁, hs₂]
  constructor
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · refine ⟨ncons 0 z, fun n => Or.inl ⟨?_, ?_⟩⟩
      · simpa [ncons] using join_two_mul_add_one h (ncons 0 z) 0
      · simpa [ncons] using hz n
    · refine ⟨ncons 1 z, fun n => Or.inr ⟨?_, ?_⟩⟩
      · simpa [ncons] using join_two_mul_add_one h (ncons 1 z) 0
      · simpa [ncons] using hz n
  · rintro ⟨z, hz⟩
    have h1 : join h z 1 = z 0 := join_two_mul_add_one h z 0
    by_cases hz0 : z 0 = 0
    · refine Or.inl ⟨fun j => z (j + 1), fun n => ?_⟩
      rcases hz n with h' | h'
      · exact h'.2
      · exact absurd (h1 ▸ h'.1) (by omega)
    · refine Or.inr ⟨fun j => z (j + 1), fun n => ?_⟩
      rcases hz n with h' | h'
      · exact absurd (h1 ▸ h'.1) hz0
      · exact h'.2

#print axioms Describability.Normal.S11.or

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.exists {Q : γ × ℕ → (ℕ → ℕ) → Prop} (hQ : S11 Q) :
    S11 fun c h => ∃ m, Q (c, m) h := by
  obtain ⟨R, hR, hs⟩ := hQ
  -- R'((c,n), h') := ∃ m, h' 1 = m ∧ R(((c,m),n), h' ∘ rTail)
  have hA : Op fun (p : (γ × ℕ) × ℕ) h' => h' 1 = p.2 ∧
      R ((p.1.1, p.2), p.1.2) (fun i => h' (rTail i)) :=
    Op.and (Op.headEq Computable.snd)
      ((hR.reindex (r := fun _ i => rTail i) (primrec_rTail.comp Primrec.snd)).comp
        (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.snd.comp Computable.fst)))
  refine ⟨_, hA.exists, fun c h => ?_⟩
  simp only [join_rTail, hs]
  constructor
  · rintro ⟨m, z, hz⟩
    refine ⟨ncons m z, fun n => ⟨m, ?_, ?_⟩⟩
    · simpa [ncons] using join_two_mul_add_one h (ncons m z) 0
    · simpa [ncons] using hz n
  · rintro ⟨z, hz⟩
    have h1 : join h z 1 = z 0 := join_two_mul_add_one h z 0
    refine ⟨z 0, fun j => z (j + 1), fun n => ?_⟩
    obtain ⟨m, hm, hr⟩ := hz n
    rw [h1] at hm
    exact hm ▸ hr

#print axioms Describability.Normal.S11.exists

/-- The m-th slice of the witness Z: from h ⊕ Z to h ⊕ (i ↦ Z⟨m, i⟩). -/
def rSlice (m i : ℕ) : ℕ := if i % 2 = 1 then 2 * Nat.pair m (i / 2) + 1 else i

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_rSlice (h z : ℕ → ℕ) (m : ℕ) :
    (fun i => join h z (rSlice m i)) = join h (fun j => z (Nat.pair m j)) := by
  refine join_ext (fun i => ?_) (fun i => ?_)
  · simp only [rSlice]; split_ifs <;> first | omega | simp
  · simp only [rSlice]; split_ifs with h1
    · rw [join_two_mul_add_one]; congr 2; omega
    · omega

#print axioms Describability.Normal.join_rSlice

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_rSlice : Primrec₂ rSlice :=
  (Primrec.cond (primrec_join_idx.comp Primrec.snd) (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp Primrec.fst
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))) Primrec.snd).of_eq
    fun p => by simp [rSlice, Bool.cond_decide]

#print axioms Describability.Normal.primrec_rSlice

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.forall {Q : γ × ℕ → (ℕ → ℕ) → Prop} (hQ : S11 Q) :
    S11 fun c h => ∀ m, Q (c, m) h := by
  obtain ⟨R, hR, hs⟩ := hQ
  -- R'((c,n), h') := R(((c, n.1), n.2), h' ∘ rSlice n.1)
  have hA : Op fun (p : γ × ℕ) h' =>
      R ((p.1, p.2.unpair.1), p.2.unpair.2) (fun i => h' (rSlice p.2.unpair.1 i)) := by
    have h1 := hR.reindex (r := fun p i => rSlice p.1.2 i)
      (primrec_rSlice.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    exact h1.comp (Computable.pair (Computable.pair Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  refine ⟨_, hA, fun c h => ?_⟩
  simp only [join_rSlice, hs]
  constructor
  · intro H
    choose z hz using H
    refine ⟨fun k => z k.unpair.1 k.unpair.2, fun n => ?_⟩
    simpa using hz n.unpair.1 n.unpair.2
  · rintro ⟨z, hz⟩ m
    refine ⟨fun j => z (Nat.pair m j), fun n => ?_⟩
    simpa using hz (Nat.pair m n)

#print axioms Describability.Normal.S11.forall

/-- Prepending a new function variable to the ⟨j, i⟩-coded function environment. -/
def fcons (f h : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k.unpair.1 = 0 then f k.unpair.2 else h (Nat.pair (k.unpair.1 - 1) k.unpair.2)

/-- From h ⊕ w to (fcons (even part of w) h) ⊕ (odd part of w). -/
def rF (i : ℕ) : ℕ :=
  if i % 2 = 1 then 2 * (2 * (i / 2) + 1) + 1
  else if (i / 2).unpair.1 = 0 then 2 * (2 * (i / 2).unpair.2) + 1
  else 2 * Nat.pair ((i / 2).unpair.1 - 1) (i / 2).unpair.2

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem join_rF (h w : ℕ → ℕ) :
    (fun i => join h w (rF i)) = join (fcons (fun j => w (2 * j)) h) (fun j => w (2 * j + 1)) := by
  refine join_ext (fun i => ?_) (fun i => ?_)
  · simp only [rF, fcons]
    have e1 : ¬ (2 * i % 2 = 1) := by omega
    have e2 : 2 * i / 2 = i := by omega
    simp only [e1, e2, if_false]
    split_ifs
    · exact join_two_mul_add_one h w _
    · exact join_two_mul h w _
  · simp only [rF]
    have e1 : (2 * i + 1) % 2 = 1 := by omega
    have e2 : (2 * i + 1) / 2 = i := by omega
    simp only [e1, e2, if_true]
    exact join_two_mul_add_one h w _

#print axioms Describability.Normal.join_rF

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_rF : Primrec rF := by
  have hk : Primrec fun i : ℕ => (i / 2).unpair := Primrec.unpair.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
  have hb : Primrec fun i : ℕ => decide ((i / 2).unpair.1 = 0) :=
    Primrec.eq.decide.comp (Primrec.fst.comp hk) (Primrec.const 0)
  have t2 : Primrec₂ fun a b : ℕ => a * b := Primrec.nat_mul
  exact (Primrec.cond primrec_join_idx
    (Primrec.succ.comp (t2.comp (Primrec.const 2) (Primrec.succ.comp
      (t2.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))))))
    (Primrec.cond hb (Primrec.succ.comp (t2.comp (Primrec.const 2)
      (t2.comp (Primrec.const 2) (Primrec.snd.comp hk))))
      (t2.comp (Primrec.const 2) (Primrec₂.natPair.comp
        (Primrec.nat_sub.comp (Primrec.fst.comp hk) (Primrec.const 1)) (Primrec.snd.comp hk))))).of_eq
    fun i => by simp [rF, Bool.cond_decide]

#print axioms Describability.Normal.primrec_rF

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem S11.existsF {Q : γ → (ℕ → ℕ) → Prop} (hQ : S11 Q) :
    S11 fun c h => ∃ f, Q c (fcons f h) := by
  obtain ⟨R, hR, hs⟩ := hQ
  refine ⟨fun p h' => R p (fun i => h' (rF i)),
    hR.reindex (r := fun _ i => rF i) (primrec_rF.comp Primrec.snd), fun c h => ?_⟩
  simp only [join_rF, hs]
  constructor
  · rintro ⟨f, z, hz⟩
    refine ⟨join f z, fun n => ?_⟩
    simpa using hz n
  · rintro ⟨w, hw⟩
    exact ⟨_, _, hw⟩

#print axioms Describability.Normal.S11.existsF

end S11

/-! ## Equivalence with Kleene normal form -/

/-- From initial segments of h and w, an initial segment of h ⊕ (even part of w). -/
def bld (σ τ : List ℕ) (L : ℕ) : List ℕ :=
  (List.range L).map fun i => if i % 2 = 1 then τ.getD (2 * (i / 2)) 0 else σ.getD (i / 2) 0

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem bld_prefN (h w : ℕ → ℕ) {L k : ℕ} (hL : L ≤ k) :
    bld (prefN h k) (prefN w k) L = prefN (join h fun j => w (2 * j)) L := by
  apply List.ext_getElem (by simp [bld])
  intro i h1 h2
  simp only [bld, List.length_map, List.length_range] at h1
  simp only [bld, List.getElem_map, List.getElem_range]
  simp only [prefN, List.getElem_ofFn, join]
  split_ifs
  · exact getD_prefN w (by omega)
  · exact getD_prefN h (by omega)

#print axioms Describability.Normal.bld_prefN

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_bld : Primrec fun p : (List ℕ × List ℕ) × ℕ => bld p.1.1 p.1.2 p.2 := by
  have hg : Primrec₂ fun (p : (List ℕ × List ℕ) × ℕ) (i : ℕ) =>
      if i % 2 = 1 then p.1.2.getD (2 * (i / 2)) 0 else p.1.1.getD (i / 2) 0 :=
    Primrec.cond (primrec_join_idx.comp Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.snd
          (Primrec.const 2))))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))) |>.to₂.of_eq
        fun p i => by simp [Bool.cond_decide]
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd) hg).of_eq fun p => rfl

#print axioms Describability.Normal.primrec_bld

/-- The checking function of the normal form for the n-th condition. -/
def chk {γ : Type*} (ℓ : γ × ℕ → ℕ → ℕ) (D : γ × ℕ → ℕ → List ℕ → Bool) (c : γ)
    (σ τ : List ℕ) (n : ℕ) : Bool :=
  bif decide (2 * n + 1 < τ.length) then
    (bif decide (ℓ (c, n) (τ.getD (2 * n + 1) 0) ≤ τ.length) then
      D (c, n) (τ.getD (2 * n + 1) 0) (bld σ τ (ℓ (c, n) (τ.getD (2 * n + 1) 0)))
    else true)
  else true

-- Coincidence of the paper's Σ¹₁ notion (Kleene normal form) and the class `S11`, one direction;
-- no separate counterpart in the paper (formalization tool).
theorem S11.normal {γ : Type*} [Primcodable γ] {P : γ → (ℕ → ℕ) → Prop} (hP : S11 P) :
    ∃ B : γ → List ℕ → List ℕ → Bool, Computable (fun p : γ × List ℕ × List ℕ => B p.1 p.2.1 p.2.2) ∧
      ∀ c h, P c h ↔ ∃ w, ∀ k, B c (prefN h k) (prefN w k) = true := by
  obtain ⟨R, ⟨ℓ, D, hℓ, hD, hs⟩, hP⟩ := hP
  refine ⟨fun c σ τ => (List.range τ.length).all (chk ℓ D c σ τ), ?_, fun c h => ?_⟩
  · have hin : Computable₂ fun (p : γ × List ℕ × List ℕ) (n : ℕ) => chk ℓ D p.1 p.2.1 p.2.2 n := by
      have hτ : Computable fun q : (γ × List ℕ × List ℕ) × ℕ => q.1.2.2 :=
        Computable.snd.comp (Computable.snd.comp Computable.fst)
      have hσ : Computable fun q : (γ × List ℕ × List ℕ) × ℕ => q.1.2.1 :=
        Computable.fst.comp (Computable.snd.comp Computable.fst)
      have hlen : Computable fun q : (γ × List ℕ × List ℕ) × ℕ => q.1.2.2.length :=
        Primrec.list_length.to_comp.comp hτ
      have h2n : Computable fun q : (γ × List ℕ × List ℕ) × ℕ => 2 * q.2 + 1 :=
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
      have ht : Computable fun q : (γ × List ℕ × List ℕ) × ℕ => q.1.2.2.getD (2 * q.2 + 1) 0 :=
        (Primrec.list_getD 0).to_comp.comp hτ h2n
      have hcn : Computable fun q : (γ × List ℕ × List ℕ) × ℕ => (q.1.1, q.2) :=
        Computable.pair (Computable.fst.comp Computable.fst) Computable.snd
      have hL : Computable fun q : (γ × List ℕ × List ℕ) × ℕ =>
          ℓ (q.1.1, q.2) (q.1.2.2.getD (2 * q.2 + 1) 0) := hℓ.comp hcn ht
      have hB : Computable fun q : (γ × List ℕ × List ℕ) × ℕ =>
          bld q.1.2.1 q.1.2.2 (ℓ (q.1.1, q.2) (q.1.2.2.getD (2 * q.2 + 1) 0)) :=
        by exact (primrec_bld.to_comp.comp (Computable.pair (Computable.pair hσ hτ) hL) :)
      have hDD : Computable fun q : (γ × List ℕ × List ℕ) × ℕ =>
          D (q.1.1, q.2) (q.1.2.2.getD (2 * q.2 + 1) 0)
            (bld q.1.2.1 q.1.2.2 (ℓ (q.1.1, q.2) (q.1.2.2.getD (2 * q.2 + 1) 0))) :=
        (hD.comp (Computable.pair hcn (Computable.pair ht hB)) :)
      exact (Computable.cond (Primrec.nat_lt.decide.to_comp.comp h2n hlen)
        (Computable.cond (Primrec.nat_le.decide.to_comp.comp hL hlen) hDD (Computable.const true))
        (Computable.const true) :)
    exact computable_list_all (f := fun p : γ × List ℕ × List ℕ => List.range p.2.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).to_comp hin
  · rw [hP]
    simp only [hs]
    constructor
    · intro ⟨z, hz⟩
      choose T hT using hz
      refine ⟨join z T, fun k => ?_⟩
      rw [List.all_eq_true]
      intro n hn
      simp only [List.mem_range, length_prefN] at hn
      simp only [chk, length_prefN]
      by_cases h1 : 2 * n + 1 < k
      · rw [getD_prefN _ h1, join_two_mul_add_one]
        by_cases h2 : ℓ (c, n) (T n) ≤ k
        · have e : (fun j => join z T (2 * j)) = z := funext fun j => join_two_mul z T j
          simp only [h1, h2, decide_true, cond_true]
          rw [bld_prefN h _ h2, e]
          exact hT n
        · simp [h1, h2]
      · simp [h1]
    · intro ⟨w, hw⟩
      refine ⟨fun j => w (2 * j), fun n => ⟨w (2 * n + 1), ?_⟩⟩
      set L := ℓ (c, n) (w (2 * n + 1))
      have hk := hw (2 * n + 2 + L)
      rw [List.all_eq_true] at hk
      have := hk n (by simp; omega)
      simp only [chk, length_prefN] at this
      rw [getD_prefN _ (by omega)] at this
      have h1 : 2 * n + 1 < 2 * n + 2 + L := by omega
      have h2 : L ≤ 2 * n + 2 + L := by omega
      have h2' : ℓ (c, n) (w (2 * n + 1)) ≤ 2 * n + 2 + L := h2
      simp only [h1, h2', decide_true, cond_true] at this
      rwa [bld_prefN h w h2] at this

#print axioms Describability.Normal.S11.normal

-- Coincidence of the paper's Σ¹₁ notion (Kleene normal form) and the class `S11`, other direction;
-- no separate counterpart in the paper (formalization tool).
theorem S11.of_normal {γ : Type*} [Primcodable γ] {P : γ → (ℕ → ℕ) → Prop}
    {B : γ → List ℕ → List ℕ → Bool}
    (hB : Computable (fun p : γ × List ℕ × List ℕ => B p.1 p.2.1 p.2.2))
    (hP : ∀ c h, P c h ↔ ∃ w, ∀ k, B c (prefN h k) (prefN w k) = true) : S11 P := by
  have hE : Computable₂ fun (p : γ × ℕ) (σ : List ℕ) =>
      B p.1 (ext (fun i => 2 * i) p.2 σ) (ext (fun i => 2 * i + 1) p.2 σ) := by
    have h1 := primrec_ext (γ := Unit) (r := fun _ i => 2 * i)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    have h2 := primrec_ext (γ := Unit) (r := fun _ i => 2 * i + 1)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    have hn : Computable fun q : (γ × ℕ) × List ℕ => ((), q.1.2, q.2) :=
      Computable.pair (Computable.const ()) (Computable.pair
        (Computable.snd.comp Computable.fst) Computable.snd)
    exact hB.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (h1.to_comp.comp hn) (h2.to_comp.comp hn)))
  refine ⟨_, Op.atom hE (p := fun q => 2 * q.2)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp, fun c h => ?_⟩
  rw [hP]
  refine exists_congr fun w => forall_congr' fun k => ?_
  rw [ext_prefN _ _ (fun i hi => by omega), ext_prefN _ _ (fun i hi => by omega)]
  simp

#print axioms Describability.Normal.S11.of_normal

/-- The paper's Σ¹₁ notion for sets of numbers (`Sigma11`) is exactly the class `S11`
(statements independent of h). Formalization tool for Kleene's normal form theorem. -/
theorem sigma11_iff_S11 {β : Type*} [Primcodable β] (A : Set β) :
    Sigma11 A ↔ S11 fun (b : β) (_ : ℕ → ℕ) => b ∈ A := by
  constructor
  · rintro ⟨B, hB, hA⟩
    refine S11.of_normal (B := fun b _ τ => B b τ) ?_ fun c h => hA c
    exact hB.comp Computable.fst (Computable.snd.comp Computable.snd)
  · intro h
    obtain ⟨B, hB, hs⟩ := h.normal
    refine ⟨fun b τ => B b ((List.range τ.length).map fun _ => 0) τ, ?_, fun b => ?_⟩
    · exact hB.comp (Computable.pair Computable.fst (Computable.pair
        ((Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
          (Primrec.const (0 : ℕ)).to₂).to_comp.comp Computable.snd) Computable.snd))
    · rw [hs b (fun _ => 0)]
      have e : ∀ k, prefN (fun _ : ℕ => (0 : ℕ)) k = (List.range k).map fun _ => 0 := fun k =>
        List.ext_getElem (by simp) fun i h1 h2 => by simp [prefN]
      simp [e]

#print axioms Describability.Normal.sigma11_iff_S11

/-- The paper's Σ¹₁ notion for sets of behaviours (`Sigma11Cl`, ℕ-valued behaviours) is exactly
the class `S11`. Formalization tool for Kleene's normal form theorem. -/
theorem sigma11Cl_iff_S11 (H : Set (ℕ → ℕ)) :
    Sigma11Cl H ↔ S11 fun (_ : Unit) (y : ℕ → ℕ) => y ∈ H := by
  constructor
  · rintro ⟨B, hB, hH⟩
    refine S11.of_normal (B := fun _ σ τ => B σ τ) ?_ fun _ y => hH y
    exact hB.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  · intro h
    obtain ⟨B, hB, hs⟩ := h.normal
    refine ⟨fun σ τ => B () σ τ, ?_, fun y => hs () y⟩
    exact hB.comp (Computable.pair (Computable.const ()) (Computable.pair Computable.fst
      Computable.snd))

#print axioms Describability.Normal.sigma11Cl_iff_S11

end Describability.Normal
