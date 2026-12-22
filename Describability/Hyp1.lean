import Describability.Thm4bc

/-!
# Theorem 14, part (b): Σ¹₁ hypotheses and hyperarithmetic functions

In the paper: Theorem 14(b): "If f is not hyperarithmetic, then it has no certification format
in which H is Σ¹₁-definable without parameters. In particular, it has none in which H is
effectively surely refutable or effectively verifiable in the limit."

**Definitions (deviation from the paper's terminology, see the report).**
* *Σ¹₁ set* (without parameters, "lightface"), in Kleene normal form: A ⊆ β is Σ¹₁ if there is
  a computable B with b ∈ A ⇔ ∃z ∈ ℕ^ℕ ∀k B(b, z↾k). Likewise for a set H ⊆ α^ℕ of behaviours:
  y ∈ H ⇔ ∃z ∀k B(y↾k, z↾k). By Kleene's normal form theorem this coincides with the sets
  definable by Σ¹₁ formulas of second-order arithmetic; this equivalence is proved in the file
  `NormalForm2` (`Normal.kleene_normal_form`, `Normal.kleene_normal_form_cl`).
* *Hyperarithmetic* f: its graph is Δ¹₁ (Σ¹₁, and its complement is also Σ¹₁). By Kleene's
  theorem (Suslin–Kleene) the Δ¹₁ sets are exactly the hyperarithmetic sets; the hierarchy
  (Kleene's O notations, the sets H(a)) is built up in the files `Hyperarithmetic1`–`5`, and the
  theorem is proved there as well (`Hyper.suslin_kleene : Hyperarithmetic f ↔ HYP f`).

**Proof.** The paper uses Kreisel's basis theorem. Here a simpler argument suffices: if (Φ, H)
is a format and H is Σ¹₁, then f(n) = m ⇔ ∃y ∈ H, Φ^y(n) = m, and f(n) ≠ m ⇔ ∃y ∈ H ∃v ≠ m,
Φ^y(n) = v (because Φ^y = f for every y ∈ H). Both are Σ¹₁, so the graph of f is Δ¹₁.
-/

namespace Describability

open Describability.CantorSpace (computable_list_all)

/-! ## Initial segments -/

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem prefN_succ {α : Type*} (y : ℕ → α) (k : ℕ) : prefN y (k + 1) = prefN y k ++ [y k] := by
  simp only [prefN]
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

#print axioms Describability.prefN_succ

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem getElem_prefN {α : Type*} (y : ℕ → α) {k i : ℕ} (h : i < (prefN y k).length) :
    (prefN y k)[i] = y i := by
  simp [prefN]

#print axioms Describability.getElem_prefN

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem take_prefN {α : Type*} (y : ℕ → α) {j k : ℕ} (h : j ≤ k) :
    (prefN y k).take j = prefN y j := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp [prefN]

#print axioms Describability.take_prefN

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem prefN_map {α β : Type*} (g : α → β) (y : ℕ → α) (k : ℕ) :
    prefN (fun i => g (y i)) k = (prefN y k).map g := by
  simp [prefN, List.map_ofFn]
  rfl

#print axioms Describability.prefN_map

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem head?_prefN {α : Type*} (y : ℕ → α) (k : ℕ) :
    (prefN y (k + 1)).head? = some (y 0) := by
  simp [prefN, List.ofFn_succ]

#print axioms Describability.head?_prefN

/-! ## Σ¹₁, Δ¹₁, hyperarithmetic -/

/-- Σ¹₁ set (without parameters) in Kleene normal form: b ∈ A ⇔ ∃z ∈ ℕ^ℕ ∀k B(b, z↾k),
B computable. -/
def Sigma11 {β : Type*} [Primcodable β] (A : Set β) : Prop :=
  ∃ B : β → List ℕ → Bool, Computable₂ B ∧
    ∀ b, b ∈ A ↔ ∃ z : ℕ → ℕ, ∀ k, B b (prefN z k) = true

/-- Δ¹₁ set: Σ¹₁, and its complement is also Σ¹₁. -/
def Delta11 {β : Type*} [Primcodable β] (A : Set β) : Prop := Sigma11 A ∧ Sigma11 Aᶜ

/-- Hyperarithmetic function: its graph is Δ¹₁ (by Kleene's theorem this is an equivalent form
of hyperarithmeticity). -/
def Hyperarithmetic (f : ℕ → ℕ) : Prop := Delta11 {p : ℕ × ℕ | f p.1 = p.2}

/-- Σ¹₁ set of behaviours (hypothesis): y ∈ H ⇔ ∃z ∀k B(y↾k, z↾k), B computable. -/
def Sigma11Cl {α : Type*} [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ B : List α → List ℕ → Bool, Computable₂ B ∧
    ∀ y, y ∈ H ↔ ∃ z : ℕ → ℕ, ∀ k, B (prefN y k) (prefN z k) = true

/-- Hypothesis effectively verifiable in the limit on a space of type ℕ^ℕ (the definition of
Section 2.4). -/
def EffLimitVerifiableN {α : Type*} [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, Computable M ∧ ∀ y, y ∈ H ↔ ∃ s, ∀ t ≥ s, M (prefN y t) = true

/-! ## Closure properties -/

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem filterMap_length_eq {α β : Type*} (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).length = l.length → ∀ x ∈ l, (f x).isSome
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    cases ha : f a with
    | none =>
      rw [List.filterMap_cons, ha] at h
      have := List.length_filterMap_le f l
      simp at h; omega
    | some b =>
      rw [List.filterMap_cons, ha] at h
      simp only [List.length_cons, add_left_inj] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [ha]
      · exact filterMap_length_eq f l h x hx

#print axioms Describability.filterMap_length_eq

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (a convenient restatement of the Σ¹₁ definition).
/-- The witness may take values in any encodable type (reducible to ℕ by encoding). -/
theorem sigma11_of_witness {β γ : Type*} [Primcodable β] [Primcodable γ] {A : Set β}
    (B : β → List γ → Bool) (hB : Computable₂ B)
    (hA : ∀ b, b ∈ A ↔ ∃ z : ℕ → γ, ∀ k, B b (prefN z k) = true) : Sigma11 A := by
  let dl : List ℕ → List γ := fun l => l.filterMap fun c => Encodable.decode (α := γ) c
  have hdl : Primrec dl := Primrec.listFilterMap Primrec.id (Primrec.decode.comp Primrec.snd).to₂
  refine ⟨fun b l => decide ((dl l).length = l.length) && B b (dl l), ?_, fun b => ?_⟩
  · have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
    have h1 : Computable fun p : β × List ℕ => decide ((dl p.2).length = p.2.length) :=
      (Primrec.eq.decide.comp (Primrec.list_length.comp (hdl.comp Primrec.snd))
        (Primrec.list_length.comp Primrec.snd)).to_comp
    have h2 : Computable fun p : β × List ℕ => dl p.2 := (hdl.comp Primrec.snd).to_comp
    have h3 := hB.comp Computable.fst h2
    exact (hand.comp h1 h3 :)
  · rw [hA]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨fun i => Encodable.encode (z i), fun k => ?_⟩
      have hd : dl (prefN (fun i => Encodable.encode (z i)) k) = prefN z k := by
        simp only [dl, prefN_map, List.filterMap_map]
        simp [Encodable.encodek]
      simp only [hd, length_prefN, decide_true, Bool.true_and]
      exact hz k
    · rintro ⟨w, hw⟩
      have hs : ∀ i, (Encodable.decode (α := γ) (w i)).isSome := by
        intro i
        have := hw (i + 1)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        refine filterMap_length_eq _ _ this.1 (w i) ?_
        rw [prefN_succ]
        simp
      let z : ℕ → γ := fun i => Option.get _ (hs i)
      have hz : ∀ k, dl (prefN w k) = prefN z k := by
        intro k
        induction k with
        | zero => simp [dl, prefN]
        | succ k ih =>
          rw [prefN_succ, prefN_succ, ← ih]
          simp only [dl, List.filterMap_append]
          congr 1
          have hk : Encodable.decode (α := γ) (w k) = some (z k) := (Option.some_get (hs k)).symm
          simp [hk]
      refine ⟨z, fun k => ?_⟩
      have := hw k
      simp only [Bool.and_eq_true] at this
      rw [← hz]
      exact this.2

#print axioms Describability.sigma11_of_witness

-- Auxiliary lemma for Theorem 14(b) and Corollary 15; no separate counterpart in the paper (standard closure property).
/-- The computable preimage of a Σ¹₁ set is Σ¹₁. -/
theorem sigma11_preimage {β β' : Type*} [Primcodable β] [Primcodable β'] {A : Set β}
    (g : β' → β) (hg : Computable g) (hA : Sigma11 A) : Sigma11 (g ⁻¹' A) := by
  obtain ⟨B, hB, hBA⟩ := hA
  refine ⟨fun b l => B (g b) l, ?_, fun b => hBA (g b)⟩
  exact (hB.comp (hg.comp Computable.fst) Computable.snd :)

#print axioms Describability.sigma11_preimage

/-! ## The key lemma: "∃y ∈ H, Φ^y(n) = v, Q(p, v)" is Σ¹₁ -/

/-- Head check from the first element of the witness (L = use, v = output). -/
def headOK {α : Type*} (Φ : List α → ℕ → Option ℕ) (Q : ℕ × ℕ → ℕ → Bool) (p : ℕ × ℕ)
    (l : List (α × ℕ × ℕ × ℕ)) : Bool :=
  (l.head?).elim true fun c => Q p c.2.2.2 && (decide (l.length ≤ c.2.2.1) ||
    (decide (Φ ((l.map Prod.fst).take c.2.2.1) p.1 = some c.2.2.2) &&
      (List.range c.2.2.1).all fun L' => decide (Φ ((l.map Prod.fst).take L') p.1 = none)))

-- Auxiliary lemma for Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem computable_headOK {α : Type*} [Primcodable α] (Φ : List α → ℕ → Option ℕ)
    (hΦ : Computable₂ Φ) (Q : ℕ × ℕ → ℕ → Bool) (hQ : Computable₂ Q) :
    Computable₂ (headOK Φ Q) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have heq : Computable₂ fun (a b : Option ℕ) => decide (a = b) := Primrec.eq.decide.to_comp
  -- g ((p, l), c)
  let T := ((ℕ × ℕ) × List (α × ℕ × ℕ × ℕ)) × (α × ℕ × ℕ × ℕ)
  have hys : Computable fun t : T => t.1.2.map Prod.fst :=
    (Primrec.list_map (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd).to₂).to_comp
  have hL : Computable fun t : T => t.2.2.2.1 :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hv : Computable fun t : T => t.2.2.2.2 :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hn : Computable fun t : T => t.1.1.1 := (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hq : Computable fun t : T => Q t.1.1 t.2.2.2.2 :=
    (hQ.comp (Computable.fst.comp Computable.fst) hv :)
  have hlen : Computable fun t : T => decide (t.1.2.length ≤ t.2.2.2.1) :=
    (Primrec.nat_le.decide.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to_comp
  have htk : Computable fun t : T => (t.1.2.map Prod.fst).take t.2.2.2.1 :=
    ((Primrec.list_take.to_comp).comp hL hys :)
  have hΦv : Computable fun t : T =>
      decide (Φ ((t.1.2.map Prod.fst).take t.2.2.2.1) t.1.1.1 = some t.2.2.2.2) := by
    have h1 := hΦ.comp htk hn
    have h2 := Computable.option_some.comp hv
    exact (heq.comp h1 h2 :)
  have hin : Computable fun u : T × ℕ =>
      decide (Φ ((u.1.1.2.map Prod.fst).take u.2) u.1.1.1.1 = none) := by
    have h0 : Computable fun u : T × ℕ => (u.1.1.2.map Prod.fst).take u.2 :=
      ((Primrec.list_take.to_comp).comp Computable.snd (hys.comp Computable.fst) :)
    have h1 := hΦ.comp h0 (hn.comp Computable.fst)
    exact (heq.comp h1 (Computable.const none) :)
  have hall : Computable fun t : T =>
      (List.range t.2.2.2.1).all fun L' => decide (Φ ((t.1.2.map Prod.fst).take L') t.1.1.1 = none) :=
    computable_list_all (f := fun t : T => List.range t.2.2.2.1)
      (p := fun t L' => decide (Φ ((t.1.2.map Prod.fst).take L') t.1.1.1 = none))
      ((Primrec.list_range.to_comp).comp hL) hin
  have hbody : Computable fun t : T => Q t.1.1 t.2.2.2.2 && (decide (t.1.2.length ≤ t.2.2.2.1) ||
      (decide (Φ ((t.1.2.map Prod.fst).take t.2.2.2.1) t.1.1.1 = some t.2.2.2.2) &&
        (List.range t.2.2.2.1).all fun L' =>
          decide (Φ ((t.1.2.map Prod.fst).take L') t.1.1.1 = none))) := by
    have h1 := hand.comp hΦv hall
    have h2 := hor.comp hlen h1
    exact (hand.comp hq h2 :)
  have hhead : Computable fun pl : (ℕ × ℕ) × List (α × ℕ × ℕ × ℕ) => pl.2.head? :=
    (Primrec.list_head?.comp Primrec.snd).to_comp
  refine (Computable.option_casesOn hhead (Computable.const true) hbody.to₂).of_eq fun pl => ?_
  cases h : pl.2.head? <;> simp [headOK, h]

#print axioms Describability.computable_headOK

-- Auxiliary lemma for Theorem 14(b) (the key step of the proof: the graph of f and its complement are Σ¹₁); no separate counterpart in the paper.
/-- If H is Σ¹₁, then {p | ∃y ∈ H ∃v, Q(p, v) ∧ Φ^y(p.1) = v} is also Σ¹₁. -/
theorem sigma11_outputs {α : Type*} [Primcodable α] (Φ : List α → ℕ → Option ℕ)
    (hΦ : Computable₂ Φ) {H : Set (ℕ → α)} (hH : Sigma11Cl H) (Q : ℕ × ℕ → ℕ → Bool)
    (hQ : Computable₂ Q) :
    Sigma11 {p : ℕ × ℕ | ∃ y ∈ H, ∃ v, Q p v = true ∧ Outputs Φ y p.1 v} := by
  obtain ⟨B, hB, hBH⟩ := hH
  let B' : ℕ × ℕ → List (α × ℕ × ℕ × ℕ) → Bool := fun p l =>
    B (l.map Prod.fst) (l.map fun c => c.2.1) && headOK Φ Q p l
  refine sigma11_of_witness B' ?_ fun p => ?_
  · have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
    have h1 : Computable fun pl : (ℕ × ℕ) × List (α × ℕ × ℕ × ℕ) => pl.2.map Prod.fst :=
      (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd).to₂).to_comp
    have h2 : Computable fun pl : (ℕ × ℕ) × List (α × ℕ × ℕ × ℕ) => pl.2.map fun c => c.2.1 :=
      (Primrec.list_map Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to₂).to_comp
    have h3 := hB.comp h1 h2
    exact (hand.comp h3 (computable_headOK Φ hΦ Q hQ) :)
  · simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, v, hq, L, hL1, hL2⟩
      obtain ⟨z, hz⟩ := (hBH y).1 hy
      refine ⟨fun i => (y i, z i, L, v), fun k => ?_⟩
      have e1 : (prefN (fun i => (y i, z i, L, v)) k).map Prod.fst = prefN y k := by
        rw [← prefN_map]
      have e2 : (prefN (fun i => (y i, z i, L, v)) k).map (fun c => c.2.1) = prefN z k := by
        rw [← prefN_map]
      simp only [B', e1, e2, hz k, Bool.true_and]
      cases k with
      | zero => simp [headOK, prefN]
      | succ k =>
        simp only [headOK, head?_prefN, Option.elim_some, e1, hq, Bool.true_and, length_prefN,
          Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range]
        by_cases hk : k + 1 ≤ L
        · exact Or.inl hk
        · right
          refine ⟨by rw [take_prefN y (by omega)]; exact hL1, fun L' hL' => ?_⟩
          rw [take_prefN y (by omega)]
          exact hL2 L' hL'
    · rintro ⟨w, hw⟩
      let y : ℕ → α := fun i => (w i).1
      let z : ℕ → ℕ := fun i => (w i).2.1
      have e1 : ∀ k, (prefN w k).map Prod.fst = prefN y k := fun k => by rw [← prefN_map]
      have e2 : ∀ k, (prefN w k).map (fun c => c.2.1) = prefN z k := fun k => by rw [← prefN_map]
      have hy : y ∈ H := by
        refine (hBH y).2 ⟨z, fun k => ?_⟩
        have := hw k
        simp only [B', Bool.and_eq_true, e1, e2] at this
        exact this.1
      refine ⟨y, hy, (w 0).2.2.2, ?_, (w 0).2.2.1, ?_, ?_⟩
      · have := hw 1
        simp only [B', Bool.and_eq_true, headOK, head?_prefN, Option.elim_some] at this
        exact this.2.1
      all_goals
        have := hw ((w 0).2.2.1 + 1)
        simp only [B', Bool.and_eq_true, headOK, head?_prefN, Option.elim_some, e1, length_prefN,
          Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
        obtain ⟨-, -, h | ⟨h1, h2⟩⟩ := this
        · omega
      · rw [take_prefN y (by omega)] at h1
        exact h1
      · intro L' hL'
        have := h2 L' hL'
        rwa [take_prefN y (by omega)] at this

#print axioms Describability.sigma11_outputs

/-! ## Theorem 14, part (b) -/

/-- In the paper: Theorem 14(b), essential part: if f has a certification format in which H is
Σ¹₁, then f is hyperarithmetic (its graph is Δ¹₁).

Deviation: the paper uses Kreisel's basis theorem; here it follows directly from uniqueness
(Φ^y = f for every y ∈ H) that the graph and its complement are both Σ¹₁. -/
theorem hyperarithmetic_of_format {α : Type*} [Primcodable α] {f : ℕ → ℕ}
    {Φ : List α → ℕ → Option ℕ} {H : Set (ℕ → α)} (hF : CertFormat f Φ H) (hH : Sigma11Cl H) :
    Hyperarithmetic f := by
  obtain ⟨hΦ, ⟨y₀, hy₀⟩, hfH⟩ := hF
  have hQ1 : Computable₂ fun (p : ℕ × ℕ) (v : ℕ) => decide (v = p.2) :=
    (Primrec.eq.decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to_comp
  have hQ2 : Computable₂ fun (p : ℕ × ℕ) (v : ℕ) => !decide (v = p.2) :=
    (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to_comp
  constructor
  · convert sigma11_outputs Φ hΦ hH _ hQ1 using 1
    ext p
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨y₀, hy₀, f p.1, h, hfH y₀ hy₀ p.1⟩
    · rintro ⟨y, hy, v, rfl, hv⟩
      exact Outputs.unique (hfH y hy p.1) hv
  · convert sigma11_outputs Φ hΦ hH _ hQ2 using 1
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro h
      exact ⟨y₀, hy₀, f p.1, h, hfH y₀ hy₀ p.1⟩
    · rintro ⟨y, hy, v, hne, hv⟩ heq
      exact hne (heq ▸ Outputs.unique hv (hfH y hy p.1))

#print axioms Describability.hyperarithmetic_of_format

/-- In the paper: Theorem 14(b), first claim: if f is not hyperarithmetic, then it has no
certification format in which H is Σ¹₁ (without parameters). -/
theorem thm14b {α : Type*} [Primcodable α] {f : ℕ → ℕ} (hf : ¬ Hyperarithmetic f) :
    ¬ ∃ (Φ : List α → ℕ → Option ℕ) (H : Set (ℕ → α)), CertFormat f Φ H ∧ Sigma11Cl H :=
  fun ⟨_, _, hF, hH⟩ => hf (hyperarithmetic_of_format hF hH)

#print axioms Describability.thm14b

/-- In the paper: proof of 14(b): "If H is effectively surely refutable, then it is a Π⁰₁ class,
hence Σ¹₁." -/
theorem sigma11Cl_of_refutable {α : Type*} [Primcodable α] {H : Set (ℕ → α)}
    (hH : EffSurelyRefutableN H) : Sigma11Cl H := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine ⟨fun l _ => (List.range (l.length + 1)).all fun j => !M (l.take j), ?_, fun y => ?_⟩
  · have hp : Computable fun q : (List α × List ℕ) × ℕ => !M (q.1.1.take q.2) := by
      have h0 : Computable fun q : (List α × List ℕ) × ℕ => q.1.1.take q.2 :=
        (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to_comp
      exact ((Primrec.not.to_comp).comp (hM.comp h0) :)
    exact computable_list_all (f := fun q : List α × List ℕ => List.range (q.1.length + 1))
      (p := fun q j => !M (q.1.take j))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))).to_comp
      hp
  · constructor
    · intro hy
      refine ⟨fun _ => 0, fun k => ?_⟩
      simp only [List.all_eq_true, List.mem_range, length_prefN, Bool.not_eq_true']
      intro j hj
      rw [take_prefN y (by omega)]
      by_contra h
      exact ((hMH y).2 ⟨j, by simpa using h⟩) hy
    · rintro ⟨z, hz⟩
      by_contra hy
      obtain ⟨n, hn⟩ := (hMH y).1 hy
      have := hz n
      simp only [List.all_eq_true, List.mem_range, length_prefN, Bool.not_eq_true'] at this
      have h := this n (by omega)
      rw [take_prefN y le_rfl, hn] at h
      exact Bool.noConfusion h

#print axioms Describability.sigma11Cl_of_refutable

/-- In the paper: proof of 14(b): "if it is effectively verifiable in the limit, then it is a
union of Π⁰₁ classes", hence Σ¹₁ (the witness is the threshold s). -/
theorem sigma11Cl_of_limitVerifiable {α : Type*} [Primcodable α] {H : Set (ℕ → α)}
    (hH : EffLimitVerifiableN H) : Sigma11Cl H := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine ⟨fun l w => (List.range l.length).all fun t => decide (t < w.headI) || M (l.take t),
    ?_, fun y => ?_⟩
  · have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
    have hp : Computable fun q : (List α × List ℕ) × ℕ =>
        decide (q.2 < q.1.2.headI) || M (q.1.1.take q.2) := by
      have h0 : Computable fun q : (List α × List ℕ) × ℕ => q.1.1.take q.2 :=
        (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to_comp
      have h1 : Computable fun q : (List α × List ℕ) × ℕ => decide (q.2 < q.1.2.headI) :=
        (Primrec.nat_lt.decide.comp Primrec.snd
          ((Primrec.list_headI.comp (Primrec.snd.comp Primrec.fst)))).to_comp
      exact (hor.comp h1 (hM.comp h0) :)
    exact computable_list_all (f := fun q : List α × List ℕ => List.range q.1.length)
      (p := fun q t => decide (t < q.2.headI) || M (q.1.take t))
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)).to_comp hp
  · rw [hMH]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨fun _ => s, fun k => ?_⟩
      simp only [List.all_eq_true, List.mem_range, length_prefN, Bool.or_eq_true,
        decide_eq_true_eq]
      intro t ht
      cases k with
      | zero => omega
      | succ k =>
        rw [take_prefN y (by omega)]
        have : (prefN (fun _ => s) (k + 1)).headI = s := by simp [prefN, List.ofFn_succ]
        rw [this]
        by_cases hts : t < s
        · exact Or.inl hts
        · exact Or.inr (hs t (by omega))
    · rintro ⟨z, hz⟩
      refine ⟨z 0, fun t ht => ?_⟩
      have := hz (t + 1)
      simp only [List.all_eq_true, List.mem_range, length_prefN, Bool.or_eq_true,
        decide_eq_true_eq] at this
      have h := this t (by omega)
      have hz0 : (prefN z (t + 1)).headI = z 0 := by simp [prefN, List.ofFn_succ]
      rw [hz0, take_prefN y (by omega)] at h
      rcases h with h | h
      · omega
      · exact h

#print axioms Describability.sigma11Cl_of_limitVerifiable

/-- In the paper: Theorem 14(b), "in particular" part: if f is not hyperarithmetic, then it has no
certification format in which H is effectively surely refutable or effectively verifiable in
the limit. -/
theorem thm14b_special {α : Type*} [Primcodable α] {f : ℕ → ℕ} (hf : ¬ Hyperarithmetic f) :
    ¬ ∃ (Φ : List α → ℕ → Option ℕ) (H : Set (ℕ → α)), CertFormat f Φ H ∧
      (EffSurelyRefutableN H ∨ EffLimitVerifiableN H) := by
  rintro ⟨Φ, H, hF, hH | hH⟩
  · exact thm14b hf ⟨Φ, H, hF, sigma11Cl_of_refutable hH⟩
  · exact thm14b hf ⟨Φ, H, hF, sigma11Cl_of_limitVerifiable hH⟩

#print axioms Describability.thm14b_special

/-- Sanity check: the two parts of Theorem 14 are consistent; every arithmetical function is
hyperarithmetic (from the format of 14(a) and Theorem 14(b)). The full characterization is
`thm14_iff` in Thm14Converse.lean. -/
theorem hyperarithmetic_of_arithmetic {f : ℕ → ℕ} (hf : ArithmeticFn f) : Hyperarithmetic f := by
  obtain ⟨Φ, hF, hH⟩ := thm14a hf
  exact hyperarithmetic_of_format hF (sigma11Cl_of_refutable hH)

#print axioms Describability.hyperarithmetic_of_arithmetic

end Describability
