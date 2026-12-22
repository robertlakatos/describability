import Describability.Cantor

/-!
# The computability part of Lemma 8

In the paper: Lemma 8: "If C ⊆ {0,1}^ℕ is a Π⁰₁ class and x is an isolated point of C (there is an
initial segment σ such that C ∩ [σ] = {x}), then x is computable."

Formalization:
* Π⁰₁ class: `C B = {ω | ∀ n, B (ω↾n) = true}` for a computable (Mathlib: `Computable`) relation
  `B : List Bool → Bool` (the definition of Section 2.5 of the paper).
* Isolated point: `C B ∩ cylinder x n₀ = {x}` for some `n₀` (σ = x↾n₀).
* Computable sequence: `Computable x` (Mathlib, `x : ℕ → Bool`).

The algorithm is the one in the paper: for the k-th bit of x let m = max(n₀, k+1); search for a
length ℓ ≥ m such that every word of length ℓ that extends σ and is "good" in B starts with the
same initial segment of length m (`Nat.rfindOpt`), and output the k-th bit. Instead of Kőnig's
lemma we use the compactness of Cantor space (the same argument).

Deviation: unlike the paper's formulation "B is a computable tree", we do not require B to be
closed under initial segments; the definition of a "good" word (all its initial segments are in
B) takes care of this.
-/

open Set Filter Topology PiNat

namespace Describability.CantorSpace

/-! ## General auxiliary lemmas -/

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem rec_all {β : Type*} (l : List β) (p : β → Bool) (d : β) :
    ∀ n ≤ l.length,
      Nat.rec (motive := fun _ => Bool) true (fun y IH => IH && p (l.getD y d)) n
        = (l.take n).all p
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := rec_all l p d n (by omega)
    have hlt : n < l.length := by omega
    simp only at ih ⊢
    rw [ih, List.take_add_one, List.all_append, List.getElem?_eq_getElem hlt]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

#print axioms Describability.CantorSpace.rec_all

/-- Mathlib's `Computable` library has no `list_all`; we obtain it from `Computable.nat_rec`. -/
theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).all (p a) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hget : Computable₂ (fun (l : List β) (n : ℕ) => l.getD n default) :=
    (Primrec.list_getD default).to_comp
  have hh : Computable₂ fun (a : α) (q : ℕ × Bool) => q.2 && p a ((f a).getD q.1 default) :=
    (hand.comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst
        (hget.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec (f := fun a => (f a).length) (g := fun _ => true)
    (Computable.list_length.comp hf) (Computable.const true) hh).of_eq fun a => ?_
  rw [rec_all (f a) (p a) default _ le_rfl, List.take_length]

#print axioms Describability.CantorSpace.computable_list_all

/-! ## Initial segments -/

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem length_pref (ω : Cantor) (n : ℕ) : (pref ω n).length = n := by simp [pref]

#print axioms Describability.CantorSpace.length_pref

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem getElem_pref (ω : Cantor) (n i : ℕ) (h : i < (pref ω n).length) :
    (pref ω n)[i] = ω i := by simp [pref]

#print axioms Describability.CantorSpace.getElem_pref

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem take_pref (ω : Cantor) {j n : ℕ} (h : j ≤ n) : (pref ω n).take j = pref ω j := by
  apply List.ext_getElem
  · simp [length_pref, h]
  · intro i h1 h2
    simp [List.getElem_take, getElem_pref]

#print axioms Describability.CantorSpace.take_pref

/-- A finite word continued with all `false`. -/
def ext0 (s : List Bool) : Cantor := fun i => s.getD i false

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem pref_ext0 (s : List Bool) {j : ℕ} (h : j ≤ s.length) : pref (ext0 s) j = s.take j := by
  apply List.ext_getElem
  · simp [length_pref, h]
  · intro i h1 h2
    have : i < s.length := by rw [length_pref] at h1; omega
    simp [getElem_pref, ext0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

#print axioms Describability.CantorSpace.pref_ext0

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem eq_of_pref_eq {ω z : Cantor} {n : ℕ} (h : pref z n = pref ω n) : z ∈ cylinder ω n := by
  intro i hi
  have h1 := congrArg (fun l => l[i]?) h
  simp only [pref, List.getElem?_ofFn] at h1
  simpa [hi] using h1

#print axioms Describability.CantorSpace.eq_of_pref_eq

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem isClosed_pref (n : ℕ) (P : List Bool → Prop) : IsClosed {ω : Cantor | P (pref ω n)} := by
  rw [← isOpen_compl_iff]
  exact isOpen_pref n (fun l => ¬ P l)

#print axioms Describability.CantorSpace.isClosed_pref

/-! ## The algorithm -/

/-- All bit strings of length `ℓ`. -/
def allLists : ℕ → List (List Bool)
  | 0 => [[]]
  | ℓ + 1 => (allLists ℓ).flatMap fun s => [false :: s, true :: s]

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem mem_allLists {ℓ : ℕ} {s : List Bool} : s ∈ allLists ℓ ↔ s.length = ℓ := by
  induction ℓ generalizing s with
  | zero => cases s <;> simp [allLists]
  | succ ℓ ih =>
    simp only [allLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t, ht, rfl | rfl⟩ <;> simp [ih.1 ht]
    · intro h
      cases s with
      | nil => simp at h
      | cons b t =>
        refine ⟨t, ih.2 (by simpa using h), ?_⟩
        cases b <;> simp

#print axioms Describability.CantorSpace.mem_allLists

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem primrec_allLists : Primrec allLists := by
  have hg : Primrec₂ fun (_ : ℕ) (L : List (List Bool)) =>
      L.flatMap fun s => [false :: s, true :: s] := by
    refine (Primrec.list_flatMap (f := fun z : ℕ × List (List Bool) => z.2)
      (g := fun (_ : ℕ × List (List Bool)) (s : List Bool) => [false :: s, true :: s])
      Primrec.snd ?_).to₂
    exact (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
        (Primrec.const ([] : List (List Bool))))).to₂
  refine (Primrec.nat_rec₁ [[]] hg).of_eq fun ℓ => ?_
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp only [allLists, ← ih]

#print axioms Describability.CantorSpace.primrec_allLists

variable (B : List Bool → Bool) (n₀ : ℕ) (σ₀ : List Bool)

/-- "Good" word: it starts with σ₀, and all its initial segments are in B. -/
def good (s : List Bool) : Bool :=
  decide (s.take n₀ = σ₀) && (List.range (s.length + 1)).all fun j => B (s.take j)

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem good_iff (s : List Bool) :
    good B n₀ σ₀ s = true ↔ s.take n₀ = σ₀ ∧ ∀ j ≤ s.length, B (s.take j) = true := by
  simp [good, List.all_eq_true, List.mem_range]

#print axioms Describability.CantorSpace.good_iff

/-- The good words of length `ℓ` agree on the first `m` bits. -/
def consistent (m ℓ : ℕ) : Bool :=
  (allLists ℓ).all fun s => (allLists ℓ).all fun s' =>
    !(good B n₀ σ₀ s && good B n₀ σ₀ s') || decide (s.take m = s'.take m)

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem consistent_iff (m ℓ : ℕ) :
    consistent B n₀ σ₀ m ℓ = true ↔ ∀ s ∈ allLists ℓ, ∀ s' ∈ allLists ℓ,
      good B n₀ σ₀ s = true → good B n₀ σ₀ s' = true → s.take m = s'.take m := by
  simp only [consistent, List.all_eq_true]
  refine forall₂_congr fun s _ => forall₂_congr fun s' _ => ?_
  cases good B n₀ σ₀ s <;> cases good B n₀ σ₀ s' <;> simp

#print axioms Describability.CantorSpace.consistent_iff

/-- There is a good word of length `ℓ`. -/
def anyGood (ℓ : ℕ) : Bool := (allLists ℓ).any (good B n₀ σ₀)

/-- The output bit: whether there is a good word of length `ℓ` whose `k`-th bit is 1. -/
def bitOut (k ℓ : ℕ) : Bool := (allLists ℓ).any fun s => good B n₀ σ₀ s && s.getD k false

/-- One step of the algorithm: the `k`-th bit at length `ℓ` (if already decided). -/
def step (k ℓ : ℕ) : Option Bool :=
  cond (decide (max n₀ (k + 1) ≤ ℓ) && anyGood B n₀ σ₀ ℓ &&
      consistent B n₀ σ₀ (max n₀ (k + 1)) ℓ)
    (some (bitOut B n₀ σ₀ k ℓ)) none

/-! ### Computability -/

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable_list_any {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).any (p a) := by
  have hnot : Computable (fun a : Bool => !a) := (Primrec.dom_bool _).to_comp
  have h : Computable fun a => !((f a).all fun b => !p a b) :=
    hnot.comp (computable_list_all hf (hnot.comp hp).to₂)
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not] at ih ⊢; rw [ih]

#print axioms Describability.CantorSpace.computable_list_any

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable_good (hB : Computable B) : Computable (good B n₀ σ₀) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have h1 : Computable fun s : List Bool => decide (s.take n₀ = σ₀) :=
    (Primrec.eq.decide.comp (Primrec.list_take.comp (Primrec.const n₀) Primrec.id)
      (Primrec.const σ₀)).to_comp
  have hp : Computable₂ fun (s : List Bool) (j : ℕ) => B (s.take j) :=
    (hB.comp (Primrec.list_take.to_comp.comp Computable.snd Computable.fst) :)
  have hr : Computable fun s : List Bool => List.range (s.length + 1) :=
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)).to_comp
  have h2 : Computable fun s : List Bool => (List.range (s.length + 1)).all fun j => B (s.take j) :=
    computable_list_all (f := fun s : List Bool => List.range (s.length + 1))
      (p := fun (s : List Bool) (j : ℕ) => B (s.take j)) hr hp
  exact hand.comp h1 h2

#print axioms Describability.CantorSpace.computable_good

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable_allLists : Computable allLists := primrec_allLists.to_comp

#print axioms Describability.CantorSpace.computable_allLists

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable_anyGood (hB : Computable B) : Computable (anyGood B n₀ σ₀) :=
  computable_list_any (f := allLists) (p := fun _ s => good B n₀ σ₀ s) computable_allLists
    ((computable_good B n₀ σ₀ hB).comp Computable.snd)

#print axioms Describability.CantorSpace.computable_anyGood

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable₂_consistent (hB : Computable B) : Computable₂ (consistent B n₀ σ₀) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have hnot : Computable (fun a : Bool => !a) := (Primrec.dom_bool _).to_comp
  have hg := computable_good B n₀ σ₀ hB
  have htake : Computable₂ (List.take : ℕ → List Bool → List Bool) := Primrec.list_take.to_comp
  have heq : Computable₂ fun a b : List Bool => decide (a = b) := Primrec.eq.decide.to_comp
  -- inner function: ((m, ℓ), s) ↦ ...
  let q : (ℕ × ℕ) × List Bool → List Bool → Bool := fun a s' =>
    !(good B n₀ σ₀ a.2 && good B n₀ σ₀ s') || decide (a.2.take a.1.1 = s'.take a.1.1)
  have hq : Computable₂ q := by
    have e1 : Computable fun z : ((ℕ × ℕ) × List Bool) × List Bool =>
        !(good B n₀ σ₀ z.1.2 && good B n₀ σ₀ z.2) :=
      hnot.comp (hand.comp (hg.comp (Computable.snd.comp Computable.fst)) (hg.comp Computable.snd))
    have e2 : Computable fun z : ((ℕ × ℕ) × List Bool) × List Bool =>
        decide (z.1.2.take z.1.1.1 = z.2.take z.1.1.1) :=
      heq.comp (htake.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
        (htake.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
    exact hor.comp e1 e2
  have hin : Computable₂ fun (a : ℕ × ℕ) (s : List Bool) => (allLists a.2).all (q (a, s)) :=
    computable_list_all (f := fun z : (ℕ × ℕ) × List Bool => allLists z.1.2)
      (p := fun z s' => q z s') (computable_allLists.comp (Computable.snd.comp Computable.fst)) hq
  have hout : Computable fun a : ℕ × ℕ => (allLists a.2).all fun s => (allLists a.2).all (q (a, s)) :=
    computable_list_all (f := fun a : ℕ × ℕ => allLists a.2)
      (p := fun a s => (allLists a.2).all (q (a, s))) (computable_allLists.comp Computable.snd) hin
  exact hout

#print axioms Describability.CantorSpace.computable₂_consistent

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable₂_bitOut (hB : Computable B) : Computable₂ (bitOut B n₀ σ₀) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hg := computable_good B n₀ σ₀ hB
  have hget : Computable₂ fun (l : List Bool) (n : ℕ) => l.getD n false :=
    (Primrec.list_getD false).to_comp
  have hp : Computable₂ fun (a : ℕ × ℕ) (s : List Bool) => good B n₀ σ₀ s && s.getD a.1 false :=
    hand.comp (hg.comp Computable.snd)
      (hget.comp Computable.snd (Computable.fst.comp Computable.fst))
  exact computable_list_any (f := fun a : ℕ × ℕ => allLists a.2)
    (p := fun a s => good B n₀ σ₀ s && s.getD a.1 false)
    (computable_allLists.comp Computable.snd) hp

#print axioms Describability.CantorSpace.computable₂_bitOut

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem computable₂_step (hB : Computable B) : Computable₂ (step B n₀ σ₀) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hm : Computable fun a : ℕ × ℕ => max n₀ (a.1 + 1) :=
    (Primrec.nat_max.comp (Primrec.const n₀) (Primrec.succ.comp Primrec.fst)).to_comp
  have c1 : Computable fun a : ℕ × ℕ => decide (max n₀ (a.1 + 1) ≤ a.2) :=
    (Primrec.nat_le.decide.comp (Primrec.nat_max.comp (Primrec.const n₀)
      (Primrec.succ.comp Primrec.fst)) Primrec.snd).to_comp
  have c2 : Computable fun a : ℕ × ℕ => anyGood B n₀ σ₀ a.2 :=
    (computable_anyGood B n₀ σ₀ hB).comp Computable.snd
  have c3 : Computable fun a : ℕ × ℕ => consistent B n₀ σ₀ (max n₀ (a.1 + 1)) a.2 :=
    (computable₂_consistent B n₀ σ₀ hB).comp hm Computable.snd
  have o : Computable fun a : ℕ × ℕ => some (bitOut B n₀ σ₀ a.1 a.2) :=
    Computable.option_some.comp (computable₂_bitOut B n₀ σ₀ hB)
  exact Computable.cond (hand.comp (hand.comp c1 c2) c3) o (Computable.const none)

#print axioms Describability.CantorSpace.computable₂_step

/-! ## Soundness -/

/-- The Π⁰₁ class under consideration. -/
def C : Set Cantor := {ω | ∀ n, B (pref ω n) = true}

variable {B n₀ σ₀}

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem good_pref {x : Cantor} (hx : x ∈ C B) (hσ : σ₀ = pref x n₀) {ℓ : ℕ} (hℓ : n₀ ≤ ℓ) :
    good B n₀ σ₀ (pref x ℓ) = true := by
  rw [good_iff, take_pref x hℓ, hσ]
  refine ⟨rfl, fun j hj => ?_⟩
  rw [length_pref] at hj
  rw [take_pref x hj]
  exact hx j

#print axioms Describability.CantorSpace.good_pref

-- Auxiliary lemma for Lemma 8; no separate counterpart in the paper (formalization tool).
theorem getD_of_take_eq {s : List Bool} {x : Cantor} {m k : ℕ} (hk : k < m)
    (h : s.take m = pref x m) : s.getD k false = x k := by
  have h1 := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_take, hk, ite_true, pref, List.getElem?_ofFn] at h1
  simp [List.getD_eq_getElem?_getD, h1]

#print axioms Describability.CantorSpace.getD_of_take_eq

/-- If consistency holds and `m ≤ ℓ`, then the first `m` bits of every good word of length `ℓ` are
x↾m. -/
theorem take_eq_of_consistent {x : Cantor} (hx : x ∈ C B) (hσ : σ₀ = pref x n₀) {m ℓ : ℕ}
    (hnm : n₀ ≤ m) (hmℓ : m ≤ ℓ) (hcons : consistent B n₀ σ₀ m ℓ = true) :
    ∀ s ∈ allLists ℓ, good B n₀ σ₀ s = true → s.take m = pref x m := by
  intro s hs hgs
  have hgx := good_pref hx hσ (le_trans hnm hmℓ)
  have hxL : pref x ℓ ∈ allLists ℓ := mem_allLists.2 (length_pref x ℓ)
  rw [(consistent_iff B n₀ σ₀ m ℓ).1 hcons s hs _ hxL hgs hgx, take_pref x hmℓ]

#print axioms Describability.CantorSpace.take_eq_of_consistent

/-- If the algorithm outputs a bit, it is correct. -/
theorem step_sound {x : Cantor} (hx : x ∈ C B) (hσ : σ₀ = pref x n₀) {k ℓ : ℕ} {b : Bool}
    (h : step B n₀ σ₀ k ℓ = some b) : b = x k := by
  simp only [step] at h
  cases hc : (decide (max n₀ (k + 1) ≤ ℓ) && anyGood B n₀ σ₀ ℓ &&
      consistent B n₀ σ₀ (max n₀ (k + 1)) ℓ) with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hmℓ, -⟩, hcons⟩ := hc
    have hall := take_eq_of_consistent hx hσ (le_max_left _ _) hmℓ hcons
    have hgx := good_pref hx hσ (le_trans (le_max_left _ _) hmℓ)
    have hxL : pref x ℓ ∈ allLists ℓ := mem_allLists.2 (length_pref x ℓ)
    have hkm : k < max n₀ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
    rw [← h]
    cases hxk : x k with
    | true =>
      simp only [bitOut, List.any_eq_true, Bool.and_eq_true]
      refine ⟨pref x ℓ, hxL, hgx, ?_⟩
      rw [getD_of_take_eq hkm (take_pref x hmℓ), hxk]
    | false =>
      rw [← Bool.not_eq_true, bitOut, List.any_eq_true]
      rintro ⟨s, hs, hgs⟩
      rw [Bool.and_eq_true] at hgs
      have hlen : s.length = ℓ := mem_allLists.1 hs
      have := getD_of_take_eq hkm (hall s hs hgs.1)
      rw [this, hxk] at hgs
      exact Bool.false_ne_true hgs.2

#print axioms Describability.CantorSpace.step_sound

/-- Compactness (Kőnig's lemma) step: for long enough ℓ the first m bits of every good word are
x↾m. -/
theorem exists_len {x : Cantor} (hσ : σ₀ = pref x n₀)
    (hiso : C B ∩ cylinder x n₀ = {x}) (m : ℕ) (hm : n₀ ≤ m) :
    ∃ i, ∀ s : List Bool, s.length = m + i → good B n₀ σ₀ s = true → s.take m = pref x m := by
  by_contra hne
  push Not at hne
  -- K i: ω whose initial segments up to length m+i are all in B, which start with σ₀, and whose
  -- first m bits are not x↾m
  let K : ℕ → Set Cantor := fun i =>
    {ω | (∀ j ≤ m + i, B (pref ω j) = true) ∧ pref ω n₀ = σ₀ ∧ pref ω m ≠ pref x m}
  have hKeq : ∀ i, K i = {ω | (fun t : List Bool => (∀ j ≤ m + i, B (t.take j) = true) ∧
      t.take n₀ = σ₀ ∧ t.take m ≠ pref x m) (pref ω (m + i))} := by
    intro i
    ext ω
    simp only [K, mem_ofPred_eq]
    rw [take_pref ω (by omega : n₀ ≤ m + i), take_pref ω (by omega : m ≤ m + i)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun j hj => by rw [take_pref ω hj]; exact h1 j hj, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun j hj => by rw [← take_pref ω hj]; exact h1 j hj, h2, h3⟩
  have hcl : ∀ i, IsClosed (K i) := fun i => by
    rw [hKeq i]
    exact isClosed_pref (m + i) (fun t : List Bool => (∀ j ≤ m + i, B (t.take j) = true) ∧
      t.take n₀ = σ₀ ∧ t.take m ≠ pref x m)
  have hmono : ∀ i, K (i + 1) ⊆ K i := by
    rintro i ω ⟨h1, h2, h3⟩
    exact ⟨fun j hj => h1 j (by omega), h2, h3⟩
  have hne' : ∀ i, (K i).Nonempty := by
    intro i
    obtain ⟨s, hlen, hgs, hneq⟩ := hne i
    rw [good_iff] at hgs
    refine ⟨ext0 s, fun j hj => ?_, ?_, ?_⟩
    · rw [pref_ext0 s (by omega)]; exact hgs.2 j (by omega)
    · rw [pref_ext0 s (by omega)]; exact hgs.1
    · rw [pref_ext0 s (by omega)]; exact hneq
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hmono
    hne' (hcl 0).isCompact hcl
  rw [mem_iInter] at hz
  have hzC : z ∈ C B := fun j => (hz j).1 j (by omega)
  have hzcyl : z ∈ cylinder x n₀ := eq_of_pref_eq ((hz 0).2.1.trans hσ)
  have : z = x := by
    have := hiso ▸ (show z ∈ C B ∩ cylinder x n₀ from ⟨hzC, hzcyl⟩)
    simpa using this
  exact (hz 0).2.2 (by rw [this])

#print axioms Describability.CantorSpace.exists_len

/-- The algorithm halts for every bit. -/
theorem step_total {x : Cantor} (hx : x ∈ C B) (hσ : σ₀ = pref x n₀)
    (hiso : C B ∩ cylinder x n₀ = {x}) (k : ℕ) : ∃ ℓ b, step B n₀ σ₀ k ℓ = some b := by
  set m := max n₀ (k + 1) with hm
  obtain ⟨i, hi⟩ := exists_len hσ hiso m (le_max_left _ _)
  refine ⟨m + i, bitOut B n₀ σ₀ k (m + i), ?_⟩
  have hgx := good_pref hx hσ (le_trans (le_max_left n₀ (k + 1)) (Nat.le_add_right m i))
  have hxL : pref x (m + i) ∈ allLists (m + i) := mem_allLists.2 (length_pref x _)
  have hc : (decide (max n₀ (k + 1) ≤ m + i) && anyGood B n₀ σ₀ (m + i) &&
      consistent B n₀ σ₀ (max n₀ (k + 1)) (m + i)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · simp only [anyGood, List.any_eq_true]
      exact ⟨_, hxL, hgx⟩
    · rw [consistent_iff]
      intro s hs s' hs' hgs hgs'
      rw [← hm, hi s (mem_allLists.1 hs) hgs, hi s' (mem_allLists.1 hs') hgs']
  simp only [step]
  rw [hc]
  rfl

#print axioms Describability.CantorSpace.step_total

/-- In the paper: Lemma 8 (complete, with the computability part). If `C B` (B computable) is a
Π⁰₁ class and `x` is an isolated point of `C B` (`C B ∩ [x↾n₀] = {x}`), then `x` is computable. -/
theorem lemma8 (B : List Bool → Bool) (hB : Computable B) (x : Cantor) (hx : x ∈ C B)
    (n₀ : ℕ) (hiso : C B ∩ cylinder x n₀ = {x}) : Computable x := by
  have hstep := computable₂_step B n₀ (pref x n₀) hB
  refine Partrec.of_eq_tot (Partrec.rfindOpt hstep) fun k => ?_
  obtain ⟨ℓ, b, hb⟩ := step_total hx rfl hiso k
  have hdom : (Nat.rfindOpt (step B n₀ (pref x n₀) k)).Dom :=
    Nat.rfindOpt_dom.2 ⟨ℓ, b, hb⟩
  have hmem := Part.get_mem hdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  have := step_sound hx rfl (Option.mem_def.1 hn)
  rw [← this]
  exact hmem

#print axioms Describability.CantorSpace.lemma8

end Describability.CantorSpace

