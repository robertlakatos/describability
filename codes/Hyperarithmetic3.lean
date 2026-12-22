import Describability.Hyperarithmetic2

/-!
# The hyperarithmetic hierarchy, part 3: rank of trees and the boundedness theorem

In the paper: "hyperarithmetic" (Theorem 14(b), Corollary 15). The first step of the harder
direction of the Suslin–Kleene theorem. The trees Tₚ = {σ | uB(p, σ)} (the trees of the
universal Σ¹₁ set, `Hyp2`): p ∉ U ⇔ Tₚ has no infinite branch ⇔ the child relation is
well-founded. The rank is an ordinal (Mathlib `Acc.rank`).

**Boundedness theorem** (`boundedness`): if A is Σ¹₁ and n ∈ A ⇔ p(n) ∉ U (with a computable p),
then there is a q ∉ U such that rank(T_{p(n)}) ≤ rank(T_q) for every n ∈ A. Proof: otherwise
every well-founded T_q would embed into some T_{p(n)} (n ∈ A), and conversely, embeddability
into a well-founded tree yields well-foundedness; so Uᶜ would be Σ¹₁, contradicting the
diagonal result of `Hyp2` (`not_sigma11_Dg`).

**Rank comparison** (`E_iff`): E(σ, τ) :⇔ "the part of Tₚ below σ is well-founded, and its rank
is ≤ the rank of the part of T_q below τ" satisfies the recursion
E(σ, τ) ⇔ ∀i [σ⌢i ∈ Tₚ → ∃j (τ⌢j ∈ T_q ∧ E(σ⌢i, τ⌢j))]; this is what the hierarchy computes in
part 5.
-/

namespace Describability.Hyper

open Nat.Partrec (Code)
open Describability.Normal

/-! ## Child relation, well-foundedness -/

/-- τ is a child of σ in Tₚ. -/
def ch (p : ℕ × ℕ) (τ σ : List ℕ) : Prop := uB p τ = true ∧ ∃ j, τ = σ ++ [j]

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem wf_ch {p : ℕ × ℕ} (hp : p ∉ U) : WellFounded (ch p) := by
  by_contra hwf
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hwf
  obtain ⟨⟨f, hf⟩⟩ := hwf
  have hdesc : ∀ m, kb (f (m + 1)) (f m) = true := by
    intro m
    obtain ⟨k, hk⟩ := (hf m).2
    rw [hk]
    exact kb_append _ (by simp)
  obtain ⟨z, hz⟩ := path_of_descending f hdesc
  apply hp
  refine ⟨z, fun j => ?_⟩
  obtain ⟨m, hm⟩ := hz j
  have hm' : prefN z j <+: f (m + 1) := by
    obtain ⟨k, hk⟩ := (hf m).2
    rw [hk]
    exact hm.trans (List.prefix_append _ _)
  rw [List.prefix_iff_eq_take.1 hm']
  exact uB_take _ _ _ (hf m).1

#print axioms Describability.Hyper.wf_ch

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem notU_of_acc {p : ℕ × ℕ} (h : Acc (ch p) []) : p ∉ U := by
  rintro ⟨z, hz⟩
  have key : ∀ σ, Acc (ch p) σ → ∀ k, σ = prefN z k → False := by
    intro σ hσ
    induction hσ with
    | intro σ _ ih =>
      intro k hk
      refine ih (prefN z (k + 1)) ⟨hz _, z k, by rw [prefN_succ, hk]⟩ (k + 1) rfl
  exact key [] h 0 (by simp [prefN])

#print axioms Describability.Hyper.notU_of_acc

/-! ## Rank -/

open Classical in
/-- The rank of the node σ in Tₚ (0 if not well-founded). -/
noncomputable def rk (p : ℕ × ℕ) (σ : List ℕ) : Ordinal.{0} :=
  if h : Acc (ch p) σ then h.rank else 0

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem rk_eq {p : ℕ × ℕ} {σ : List ℕ} (h : Acc (ch p) σ) :
    rk p σ = ⨆ b : {b // ch p b σ}, Order.succ (rk p b.1) := by
  rw [rk, dif_pos h, Acc.rank_eq]
  congr 1
  funext b
  rw [rk, dif_pos (h.inv b.2)]

#print axioms Describability.Hyper.rk_eq

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem rk_lt {p : ℕ × ℕ} {σ τ : List ℕ} (h : Acc (ch p) σ) (hc : ch p τ σ) : rk p τ < rk p σ := by
  have := Acc.rank_lt_of_rel h hc
  simp only [rk, dif_pos h, dif_pos (h.inv hc)]
  exact this

#print axioms Describability.Hyper.rk_lt

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- If ρ < rank(σ), then there is a child whose rank is ≥ ρ. -/
theorem exists_child_ge {p : ℕ × ℕ} {σ : List ℕ} (h : Acc (ch p) σ) {o : Ordinal.{0}}
    (ho : o < rk p σ) : ∃ j, uB p (σ ++ [j]) = true ∧ o ≤ rk p (σ ++ [j]) := by
  rw [rk_eq h, Ordinal.lt_iSup_iff] at ho
  obtain ⟨⟨b, hb, j, rfl⟩, hlt⟩ := ho
  exact ⟨j, hb, Order.lt_succ_iff.1 hlt⟩

#print axioms Describability.Hyper.exists_child_ge

/-- E(σ, τ): the part of Tₚ below σ is well-founded, and its rank is at most the rank of the part
of T_q below τ. -/
def E (p q : ℕ × ℕ) (σ τ : List ℕ) : Prop := Acc (ch p) σ ∧ rk p σ ≤ rk q τ

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The recursion of rank comparison (τ is a well-founded node of T_q). -/
theorem E_iff {p q : ℕ × ℕ} {τ : List ℕ} (hτ : Acc (ch q) τ) (σ : List ℕ) :
    E p q σ τ ↔ ∀ i, uB p (σ ++ [i]) = true →
      ∃ j, uB q (τ ++ [j]) = true ∧ E p q (σ ++ [i]) (τ ++ [j]) := by
  constructor
  · rintro ⟨hσ, hle⟩ i hi
    have hc : ch p (σ ++ [i]) σ := ⟨hi, i, rfl⟩
    have hlt := (rk_lt hσ hc).trans_le hle
    obtain ⟨j, hj, hge⟩ := exists_child_ge hτ hlt
    exact ⟨j, hj, hσ.inv hc, hge⟩
  · intro H
    have hacc : Acc (ch p) σ := by
      refine Acc.intro σ fun y hy => ?_
      obtain ⟨hyu, i, rfl⟩ := hy
      obtain ⟨j, _, hE⟩ := H i hyu
      exact hE.1
    refine ⟨hacc, ?_⟩
    rw [rk_eq hacc]
    refine Ordinal.iSup_le fun ⟨y, hyu, i, hy⟩ => ?_
    subst hy
    obtain ⟨j, hj, _, hle⟩ := H i hyu
    exact Order.succ_le_of_lt (hle.trans_lt (rk_lt hτ ⟨hj, j, rfl⟩))

#print axioms Describability.Hyper.E_iff

/-! ## Embeddings -/

/-- F embeds the tree T_q into the tree Tₚ (on list codes): F(∅) = ∅, F(σ⌢i) is a one-element
extension of F(σ), and nodes of T_q go to nodes of Tₚ. -/
def Emb (q p : ℕ × ℕ) (F : ℕ → ℕ) : Prop :=
  F 0 = 0 ∧
  (∀ a i, (ofL (F (Encodable.encode (ofL a ++ [i])))).length = (ofL (F a)).length + 1 ∧
    (ofL (F (Encodable.encode (ofL a ++ [i])))).dropLast = ofL (F a)) ∧
  ∀ a, uB q (ofL a) = true → uB p (ofL (F a)) = true

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem ofL_encode (σ : List ℕ) : ofL (Encodable.encode σ) = σ := by
  simp [ofL]

#print axioms Describability.Hyper.ofL_encode

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem ofL_zero : ofL 0 = [] := by
  simpa using ofL_encode []

#print axioms Describability.Hyper.ofL_zero

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- Embedding into a well-founded tree: if Tₚ has no infinite branch, neither does T_q. -/
theorem notU_of_emb {q p : ℕ × ℕ} {F : ℕ → ℕ} (hF : Emb q p F) (hp : p ∉ U) : q ∉ U := by
  rintro ⟨z, hz⟩
  apply hp
  let X : ℕ → List ℕ := fun k => ofL (F (Encodable.encode (prefN z k)))
  let w : ℕ → ℕ := fun k => (X (k + 1)).getD k 0
  have hX : ∀ k, X k = prefN w k := by
    intro k
    induction k with
    | zero =>
      show ofL (F (Encodable.encode (prefN z 0))) = prefN w 0
      have : Encodable.encode (prefN z 0) = 0 := by simp [prefN]
      rw [this, hF.1]; simp [prefN, ofL_zero]
    | succ k ih =>
      obtain ⟨hlen, hdrop⟩ := hF.2.1 (Encodable.encode (prefN z k)) (z k)
      rw [ofL_encode, ← prefN_succ] at hlen hdrop
      change (X (k + 1)).length = (X k).length + 1 at hlen
      change (X (k + 1)).dropLast = X k at hdrop
      rw [ih, length_prefN] at hlen
      rw [ih] at hdrop
      have hne : X (k + 1) ≠ [] := fun h => by simp [h] at hlen
      rw [← List.dropLast_append_getLast hne, hdrop, prefN_succ]
      congr 2
      rw [List.getLast_eq_getElem]
      simp only [hlen, Nat.add_sub_cancel]
      show _ = (X (k + 1)).getD k 0
      rw [List.getD_eq_getElem _ _ (by omega)]
  refine ⟨w, fun k => ?_⟩
  rw [← hX k]
  exact hF.2.2 _ (by rw [ofL_encode]; exact hz k)

#print axioms Describability.Hyper.notU_of_emb

open Classical in
/-- The rank-guided embedding (by recursion on reversed lists). -/
noncomputable def embG (q p : ℕ × ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: ρ =>
    embG q p ρ ++ [if h : ∃ j, uB p (embG q p ρ ++ [j]) = true ∧
        rk q (ρ.reverse ++ [i]) ≤ rk p (embG q p ρ ++ [j]) then Classical.choose h else 0]

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- If T_q and Tₚ are well-founded and rank(T_q) < rank(Tₚ), then T_q embeds into Tₚ. -/
theorem emb_of_rk_lt {q p : ℕ × ℕ} (hq : q ∉ U) (hp : p ∉ U) (hlt : rk q [] < rk p []) :
    ∃ F, Emb q p F := by
  have aq : ∀ σ, Acc (ch q) σ := (wf_ch hq).apply
  have ap : ∀ σ, Acc (ch p) σ := (wf_ch hp).apply
  let F : ℕ → ℕ := fun a => Encodable.encode (embG q p (ofL a).reverse)
  -- the invariant
  have inv : ∀ σ, uB q σ = true →
      uB p (embG q p σ.reverse) = true ∧ rk q σ ≤ rk p (embG q p σ.reverse) := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil =>
      intro _
      obtain ⟨j, hj, _⟩ := exists_child_ge (ap []) hlt
      exact ⟨by simpa [embG] using uB_take p ([] ++ [j]) 0 hj, by simpa [embG] using hlt.le⟩
    | append_singleton σ i ih =>
      intro hσi
      have hσ : uB q σ = true := by
        have := uB_take q (σ ++ [i]) σ.length hσi
        simpa using this
      obtain ⟨h1, h2⟩ := ih hσ
      have hlt' : rk q (σ ++ [i]) < rk p (embG q p σ.reverse) :=
        (rk_lt (aq σ) ⟨hσi, i, rfl⟩).trans_le h2
      have hex : ∃ j, uB p (embG q p σ.reverse ++ [j]) = true ∧
          rk q (σ.reverse.reverse ++ [i]) ≤ rk p (embG q p σ.reverse ++ [j]) := by
        simpa only [List.reverse_reverse] using exists_child_ge (ap _) hlt'
      have e : embG q p (σ ++ [i]).reverse =
          embG q p σ.reverse ++ [Classical.choose hex] := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, embG, dif_pos hex]
      rw [e]
      have hc := Classical.choose_spec hex
      generalize Classical.choose hex = j at hc ⊢
      rw [List.reverse_reverse] at hc
      exact hc
  refine ⟨F, ?_, fun a i => ?_, fun a ha => ?_⟩
  · simp [F, ofL_zero, embG]
  · simp only [F, ofL_encode, List.reverse_append, List.reverse_singleton, List.singleton_append,
      embG]
    constructor
    · simp
    · simp
  · simp only [F, ofL_encode]
    exact (inv _ ha).1

#print axioms Describability.Hyper.emb_of_rk_lt

/-! ## The boundedness theorem -/

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The embedding condition is Δ (arithmetical) in F. -/
theorem dl_emb : Dl fun (c : (ℕ × ℕ) × (ℕ × ℕ)) F => Emb c.1 c.2 F := by
  have h1 : Dl fun (_ : (ℕ × ℕ) × (ℕ × ℕ)) F => F 0 = 0 :=
    (dl_atom (R := fun _ a => decide (a = 0)) (Primrec.eq.decide.to_comp.comp Computable.snd
      (Computable.const 0)) (Computable.const 0)).of_iff fun _ _ => by simp
  have hofL : Primrec ofL := Primrec.ofNat (List ℕ)
  -- c' = ((c, a), i)
  have h2 : Dl fun (c' : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) F =>
      (ofL (F (Encodable.encode (ofL c'.1.2 ++ [c'.2])))).length = (ofL (F c'.1.2)).length + 1 ∧
      (ofL (F (Encodable.encode (ofL c'.1.2 ++ [c'.2])))).dropLast = ofL (F c'.1.2) := by
    have hR : Computable fun x : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ × ℕ =>
        decide ((ofL x.2.1).length = (ofL x.2.2).length + 1) &&
          decide ((ofL x.2.1).dropLast = ofL x.2.2) := by
      have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
      have hdl : Primrec (fun l : List ℕ => l.dropLast) := by
        exact (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
          Primrec.id).of_eq fun l => by simp [List.dropLast_eq_take]
      exact (hand.comp (Primrec.eq.decide.comp (Primrec.list_length.comp
        (hofL.comp (Primrec.fst.comp Primrec.snd))) (Primrec.succ.comp (Primrec.list_length.comp
          (hofL.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.eq.decide.comp (hdl.comp (hofL.comp (Primrec.fst.comp Primrec.snd)))
          (hofL.comp (Primrec.snd.comp Primrec.snd)))).to_comp
    have hpos : Computable fun c' : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        Encodable.encode (ofL c'.1.2 ++ [c'.2]) :=
      (Primrec.encode.comp (Primrec.list_append.comp (hofL.comp (Primrec.snd.comp
        Primrec.fst)) (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to_comp
    exact (dl_atom2 (R := fun _ a b => decide ((ofL a).length = (ofL b).length + 1) &&
      decide ((ofL a).dropLast = ofL b)) hR hpos (Computable.snd.comp Computable.fst)).of_iff
        fun _ _ => by simp
  have h3 : Dl fun (c' : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) F =>
      uB c'.1.1 (ofL c'.2) = true → uB c'.1.2 (ofL (F c'.2)) = true := by
    refine (dl_atom (R := fun c' b => !uB c'.1.1 (ofL c'.2) || uB c'.1.2 (ofL b)) ?_
      Computable.snd).of_iff fun c F => by
        cases uB c.1.1 (ofL c.2) <;> simp
    have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
    exact (hor.comp (Primrec.not.comp (primrec_uB.comp (Primrec.fst.comp (Primrec.fst.comp
      Primrec.fst)) (hofL.comp (Primrec.snd.comp Primrec.fst))))
      (primrec_uB.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (hofL.comp
        Primrec.snd))).to_comp
  exact (h1.and ((Dl.forall (Dl.forall h2)).and (Dl.forall h3))).of_iff fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_emb

/-- **Boundedness theorem** (a step in the proof of the Suslin–Kleene theorem; no separate
counterpart in the paper): if A is Σ¹₁ and n ∈ A ⇔ p(n) ∉ U, then the rank of a single
well-founded tree T_q bounds the ranks of all T_{p(n)} (n ∈ A). -/
theorem boundedness {A : Set ℕ} (hA : Sigma11 A) {p : ℕ → ℕ × ℕ} (hp : Computable p)
    (hpA : ∀ n, n ∈ A ↔ p n ∉ U) : ∃ q, q ∉ U ∧ ∀ n ∈ A, rk (p n) [] ≤ rk q [] := by
  by_contra H
  push_neg at H
  -- Uᶜ = {q | ∃F ∃n (n ∈ A ∧ T_q ↪ T_{p(n)})}
  have hS : S11 fun (q : ℕ × ℕ) F => ∃ n, n ∈ A ∧ Emb q (p n) F := by
    have hAn : S11 fun (c : (ℕ × ℕ) × ℕ) (_ : ℕ → ℕ) => c.2 ∈ A :=
      ((sigma11_iff_S11 A).1 hA).comp Computable.snd
    have hE : S11 fun (c : (ℕ × ℕ) × ℕ) F => Emb c.1 (p c.2) F :=
      (dl_emb.comp (Computable.pair Computable.fst (hp.comp Computable.snd))).1
    exact (hAn.and hE).exists.of_iff fun _ _ => Iff.rfl
  have hUc : Sigma11 {q : ℕ × ℕ | q ∉ U} := by
    convert sigma11_exists_fun hS using 1
    ext q
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hq
      obtain ⟨n, hn, hlt⟩ := H q hq
      obtain ⟨F, hF⟩ := emb_of_rk_lt hq ((hpA n).1 hn) hlt
      exact ⟨F, n, hn, hF⟩
    · rintro ⟨F, n, hn, hF⟩
      exact notU_of_emb hF ((hpA n).1 hn)
  apply not_sigma11_Dg
  convert sigma11_preimage (fun k : ℕ => (k, k)) (Computable.pair Computable.id Computable.id)
    hUc using 1
  ext k
  simp [Dg]

#print axioms Describability.Hyper.boundedness

end Describability.Hyper
