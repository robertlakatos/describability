import Describability.Interactive
import Describability.Hyperarithmetic5

/-!
# The gap between topological and effective testability (the paper's second further direction)

In the paper: Section 5.3, second further direction. Theorems 1 and 2 hold for every judge;
Theorem 9, Corollary 10 and Theorem 14 are about computable judges. Here the judge may use an
oracle x ∈ ℕ^ℕ, and we ask which part of the failure comes from observation itself and which part
from the judge being a machine.

**Definitions.**
* `RecFn x g`: g is computable from x (g ≤_T x), use-style: g(b) = c ⇔ ∃L D(b, c, x↾L) with D
  computable. For g : ℕ → ℕ this is by definition the relation `Hyper.RecIn` of the
  Suslin–Kleene files (`recFn_iff_recIn`). Mathlib's `RecursiveIn` is not used, and equivalence
  with it is not proved.
* `EffSurelyVerifiableRel x`, `EffSurelyRefutableRel x`, `EffLimitVerifiableRel x`: the testing
  notions of Section 2.4 with a judge computable from x.

**Results.**
1. Topologically testable = effectively testable relative to some oracle (`…_iff_exists_oracle`).
   Known: Moschovakis (2009), Theorem 3E.4.
2. ¬K has no oracle at all (`thm2_every_oracle`), and an x-judge cannot certify "not computable
   from x" either (`thm2_relativized`). In Cantor space {χ} is surely refutable, and also
   verifiable in the limit, by an x-judge exactly when χ ≤_T x (`singleton_refutable_iff`, `singleton_limit_iff`): only a judge at least as
   strong as χ recognizes χ. In Baire space this fails (`baire_gap` in `OracleThm14.lean`,
   `baire_gap_nat` in `OracleSupplement.lean`).
3. Theorem 9 relativizes (`thm9_rel_refutable`, `thm9_rel_limit`). Theorem 14 relativizes too, see
   `OracleThm14.lean`.
-/

namespace Describability.Oracle

open Set
open Describability.CantorSpace Describability.Interactive Describability.Normal

/-! ## Computability relative to an oracle -/

section RecFn

variable {β β' γ δ : Type*} [Primcodable β] [Primcodable β'] [Primcodable γ] [Primcodable δ]

/-- g ≤_T x for functions between encodable types: the graph of g is Σ⁰₁ in x
(g(b) = c ⇔ ∃L D(b, c, x↾L), D computable). -/
def RecFn (x : ℕ → ℕ) (g : β → γ) : Prop :=
  ∃ D : β → γ → List ℕ → Bool, Computable (fun p : β × γ × List ℕ => D p.1 p.2.1 p.2.2) ∧
    ∀ b c, g b = c ↔ ∃ L, D b c (prefN x L) = true

/-- For number-theoretic functions this is the relative computability used for the
hyperarithmetic hierarchy. -/
theorem recFn_iff_recIn (x f : ℕ → ℕ) : RecFn x f ↔ Hyper.RecIn x f := Iff.rfl

#print axioms Describability.Oracle.recFn_iff_recIn

/-- Computable functions are computable from every oracle. -/
theorem RecFn.of_computable (x : ℕ → ℕ) {g : β → γ} (hg : Computable g) : RecFn x g := by
  classical
  refine ⟨fun b c _ => decide (g b = c), ?_, fun b c => by simp⟩
  exact (Primrec.eq.decide.to_comp.comp (hg.comp Computable.fst)
    (Computable.fst.comp Computable.snd)).of_eq fun _ => by simp

#print axioms Describability.Oracle.RecFn.of_computable

-- Auxiliary lemma for the relativized results; no separate counterpart in the paper (formalization tool).
theorem RecFn.comp {x : ℕ → ℕ} {g : β → γ} (hg : RecFn x g) {f : β' → β} (hf : Computable f) :
    RecFn x fun b => g (f b) := by
  obtain ⟨D, hD, hs⟩ := hg
  exact ⟨fun b c σ => D (f b) c σ, hD.comp (Computable.pair (hf.comp Computable.fst)
    Computable.snd), fun b c => hs (f b) c⟩

#print axioms Describability.Oracle.RecFn.comp

-- Auxiliary lemma for the relativized results; no separate counterpart in the paper (formalization tool).
/-- Computable post-processing of a yes/no function. -/
theorem RecFn.map_bool {x : ℕ → ℕ} {g : β → Bool} (hg : RecFn x g) {F : β → Bool → δ}
    (hF : Computable₂ F) : RecFn x fun b => F b (g b) := by
  classical
  obtain ⟨D, hD, hs⟩ := hg
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have hpart : ∀ v : Bool, Computable fun p : β × δ × List ℕ =>
      decide (F p.1 v = p.2.1) && D p.1 v p.2.2 := fun v =>
    hand.comp ((Primrec.eq.decide.to_comp.comp (hF.comp Computable.fst (Computable.const v))
      (Computable.fst.comp Computable.snd)).of_eq fun _ => by simp)
      (hD.comp (Computable.pair Computable.fst (Computable.pair (Computable.const v)
        (Computable.snd.comp Computable.snd))))
  refine ⟨fun b d σ => (decide (F b true = d) && D b true σ) ||
    (decide (F b false = d) && D b false σ), hor.comp (hpart true) (hpart false), fun b d => ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨L, hL⟩ := (hs b (g b)).1 rfl
    refine ⟨L, ?_⟩
    cases hv : g b <;> rw [hv] at h hL
    · exact Or.inr ⟨h, hL⟩
    · exact Or.inl ⟨h, hL⟩
  · rintro ⟨L, ⟨h, hL⟩ | ⟨h, hL⟩⟩
    · rw [(hs b true).2 ⟨L, hL⟩]; exact h
    · rw [(hs b false).2 ⟨L, hL⟩]; exact h

#print axioms Describability.Oracle.RecFn.map_bool

/-- Every function is computable from some oracle (namely from its own graph). -/
theorem exists_oracle (g : β → γ) : ∃ x : ℕ → ℕ, RecFn x g := by
  classical
  let x : ℕ → ℕ := fun n => (Encodable.decode (α := β) n).elim 0 fun b => Encodable.encode (g b)
  refine ⟨x, fun b c σ => decide (Encodable.encode b < σ.length) &&
    decide (σ.getD (Encodable.encode b) 0 = Encodable.encode c), ?_, fun b c => ?_⟩
  · have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    have hb : Primrec fun p : β × γ × List ℕ => Encodable.encode p.1 :=
      Primrec.encode.comp Primrec.fst
    exact (hand.comp (Primrec.nat_lt.decide.comp hb (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.snd))) (Primrec.eq.decide.comp ((Primrec.list_getD 0).comp
        (Primrec.snd.comp Primrec.snd) hb) (Primrec.encode.comp
          (Primrec.fst.comp Primrec.snd)))).to_comp
  · have hx : x (Encodable.encode b) = Encodable.encode (g b) := by simp [x]
    simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefN]
    constructor
    · rintro rfl
      refine ⟨Encodable.encode b + 1, Nat.lt_succ_self _, ?_⟩
      rw [Normal.getD_prefN x (Nat.lt_succ_self _), hx]
    · rintro ⟨L, h1, h2⟩
      rw [Normal.getD_prefN x h1, hx] at h2
      exact Encodable.encode_injective h2

#print axioms Describability.Oracle.exists_oracle

end RecFn

/-! ## The testing notions with an oracle -/

section Notions

variable {α : Type*} [Primcodable α]

/-- Surely verifiable by a judge computable from x. -/
def EffSurelyVerifiableRel (x : ℕ → ℕ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, RecFn x M ∧ ∀ y, y ∈ H ↔ ∃ n, M (prefN y n) = true

/-- Surely refutable by a judge computable from x. -/
def EffSurelyRefutableRel (x : ℕ → ℕ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, RecFn x M ∧ ∀ y, y ∉ H ↔ ∃ n, M (prefN y n) = true

/-- Verifiable in the limit by a judge computable from x. -/
def EffLimitVerifiableRel (x : ℕ → ℕ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, RecFn x M ∧ ∀ y, y ∈ H ↔ ∃ s, ∀ t ≥ s, M (prefN y t) = true

/-- In the paper: Section 5.3, the gap: a hypothesis is surely verifiable by some method exactly
when it is effectively surely verifiable relative to some oracle (boldface Σ⁰₁ is the union of the
relativized lightface classes; known: Moschovakis 2009, Theorem 3E.4). -/
theorem surely_iff_exists_oracle (H : Set (ℕ → α)) :
    SurelyVerifiableN H ↔ ∃ x, EffSurelyVerifiableRel x H :=
  ⟨fun ⟨M, hM⟩ => (exists_oracle M).imp fun _ hx => ⟨M, hx, hM⟩, fun ⟨_, M, _, hM⟩ => ⟨M, hM⟩⟩

#print axioms Describability.Oracle.surely_iff_exists_oracle

/-- In the paper: Section 5.3, the gap: the same for sure refutation (Π⁰₁). -/
theorem refutable_iff_exists_oracle (H : Set (ℕ → α)) :
    SurelyVerifiableN Hᶜ ↔ ∃ x, EffSurelyRefutableRel x H :=
  ⟨fun ⟨M, hM⟩ => (exists_oracle M).imp fun _ hx => ⟨M, hx, hM⟩, fun ⟨_, M, _, hM⟩ => ⟨M, hM⟩⟩

#print axioms Describability.Oracle.refutable_iff_exists_oracle

/-- In the paper: Section 5.3, the gap: the same for verification in the limit (Σ⁰₂). -/
theorem limit_iff_exists_oracle (H : Set (ℕ → α)) :
    LimitVerifiableN H ↔ ∃ x, EffLimitVerifiableRel x H :=
  ⟨fun ⟨M, hM⟩ => (exists_oracle M).imp fun _ hx => ⟨M, hx, hM⟩, fun ⟨_, M, _, hM⟩ => ⟨M, hM⟩⟩

#print axioms Describability.Oracle.limit_iff_exists_oracle

/-- In the paper: Section 5.3, the gap, in topological terms: the open sets of Cantor space are
exactly the hypotheses surely verifiable relative to some oracle. -/
theorem isOpen_iff_exists_oracle (H : Set Cantor) :
    IsOpen H ↔ ∃ x, EffSurelyVerifiableRel x H :=
  (surelyVerifiable_iff_isOpen H).symm.trans (surely_iff_exists_oracle H)

#print axioms Describability.Oracle.isOpen_iff_exists_oracle

/-- What a computable judge can test, every oracle judge can test. -/
theorem refutableRel_of_eff (x : ℕ → ℕ) {H : Set (ℕ → α)} (h : EffSurelyRefutableN H) :
    EffSurelyRefutableRel x H :=
  let ⟨M, hM, hH⟩ := h; ⟨M, RecFn.of_computable x hM, hH⟩

#print axioms Describability.Oracle.refutableRel_of_eff

-- Auxiliary lemma for the relativized results; no separate counterpart in the paper (formalization tool).
/-- Lemma 7(a) relativized: a nonempty hypothesis verifiable in the limit relative to x contains a
nonempty hypothesis surely refutable relative to x. -/
theorem exists_refutable_subset {x : ℕ → ℕ} {H : Set (ℕ → α)} (hH : EffLimitVerifiableRel x H)
    (hne : H.Nonempty) : ∃ H' ⊆ H, H'.Nonempty ∧ EffSurelyRefutableRel x H' := by
  obtain ⟨M, hM, hs⟩ := hH
  obtain ⟨y, hy⟩ := hne
  obtain ⟨s, hys⟩ := (hs y).1 hy
  refine ⟨{y | ∀ t ≥ s, M (prefN y t) = true}, fun z hz => (hs z).2 ⟨s, hz⟩, ⟨y, hys⟩,
    fun l => decide (s ≤ l.length) && !M l, ?_, fun z => ?_⟩
  · have hF : Computable₂ fun (l : List α) (b : Bool) => decide (s ≤ l.length) && !b :=
      ((Primrec.dom_bool₂ fun a b : Bool => a && !b).comp
        (Primrec.nat_le.decide.comp (Primrec.const s) (Primrec.list_length.comp Primrec.fst))
        Primrec.snd).to_comp
    exact hM.map_bool hF
  · simp

#print axioms Describability.Oracle.exists_refutable_subset

end Notions

/-! ## ¬K: no oracle helps -/

/-- In the paper: Theorem 2 with an oracle: no judge, whatever oracle it uses, verifies ¬K in the
limit. This part of the failure comes from observation, not from the judge being a machine. -/
theorem thm2_every_oracle (x : ℕ → ℕ) : ¬ EffLimitVerifiableRel x (Kᶜ : Set Cantor) :=
  fun ⟨M, _, hM⟩ => thm2 ⟨M, fun ω => (hM ω).symm⟩

#print axioms Describability.Oracle.thm2_every_oracle

/-- The behaviours computable from x are countably many (one program for each). -/
theorem countable_recFn (x : ℕ → ℕ) : {ω : Cantor | RecFn x ω}.Countable := by
  let P := ℕ × Bool × List ℕ
  let F : {f : ℕ → ℕ // Computable f} → Set Cantor := fun f =>
    {ω | ∀ n b, ω n = b ↔ ∃ L, f.1 (Encodable.encode ((n, b, prefN x L) : P)) = 1}
  have : Countable {f : ℕ → ℕ // Computable f} := inferInstance
  refine (Set.countable_iUnion (t := F) fun f => ?_).mono ?_
  · refine Set.Subsingleton.countable fun ω hω ω' hω' => ?_
    funext n
    exact ((hω' n (ω n)).2 ((hω n (ω n)).1 rfl)).symm
  · rintro ω ⟨D, hD, hs⟩
    let g : ℕ → ℕ := fun c => (Encodable.decode (α := P) c).elim 0
      fun p => (D p.1 p.2.1 p.2.2).toNat
    have hg : Computable g := by
      have h1 : Computable₂ fun (_ : ℕ) (p : P) => (D p.1 p.2.1 p.2.2).toNat :=
        (Primrec.dom_bool _).to_comp.comp (hD.comp Computable.snd)
      refine (Computable.option_casesOn Computable.decode (Computable.const 0) h1).of_eq
        fun c => ?_
      simp only [g]
      cases Encodable.decode (α := P) c <;> rfl
    refine mem_iUnion.2 ⟨⟨g, hg⟩, fun n b => ?_⟩
    rw [hs]
    refine exists_congr fun L => ?_
    simp only [g, Encodable.encodek, Option.elim_some]
    cases D n b (prefN x L) <;> simp

#print axioms Describability.Oracle.countable_recFn

/-- In the paper: Theorem 2 relativized: for every x, no judge at all (not even one using x or a
stronger oracle) verifies in the limit the hypothesis "the respondent is not computable from x".
A judge above the machines meets the same limit one level higher. -/
theorem thm2_relativized (x : ℕ → ℕ) :
    ¬ LimitVerifiable {ω : Cantor | ¬ RecFn x ω} := by
  rintro ⟨M, hM⟩
  exact thm2_general {ω | RecFn x ω} (countable_recFn x)
    (fun ω hω => RecFn.of_computable x (D_subset_K hω)) ⟨M, fun ω => (hM ω).symm⟩

#print axioms Describability.Oracle.thm2_relativized

/-! ## Single behaviours in Cantor space -/

/-- The judge's program D says "no" on some initial segment of the word s within the oracle
segment σ. -/
def hitB (D : List Bool → Bool → List ℕ → Bool) (s : List Bool) (σ : List ℕ) : Bool :=
  (List.range (σ.length + 1)).any fun j => (List.range (σ.length + 1)).any fun i =>
    D (s.take j) true (σ.take i)

/-- The search of the relativized Lemma 8 for {χ}: every word of length L whose k-th bit differs
from b is refuted by the judge on some initial segment, with oracle use at most L. -/
def singleSearch (D : List Bool → Bool → List ℕ → Bool) (k : ℕ) (b : Bool) (σ : List ℕ) : Bool :=
  decide (k < σ.length) &&
    (allLists σ.length).all fun s => decide (s.getD k false = b) || hitB D s σ

-- Auxiliary lemma for the relativized results; no separate counterpart in the paper (formalization tool).
theorem computable_hitB {D : List Bool → Bool → List ℕ → Bool}
    (hD : Computable fun p : List Bool × Bool × List ℕ => D p.1 p.2.1 p.2.2) :
    Computable₂ (hitB D) := by
  have h3 : Computable₂ fun (q : (List Bool × List ℕ) × ℕ) (i : ℕ) =>
      D (q.1.1.take q.2) true (q.1.2.take i) := by
    have e1 : Computable fun p : ((List Bool × List ℕ) × ℕ) × ℕ => p.1.1.1.take p.1.2 :=
      (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
    have e2 : Computable fun p : ((List Bool × List ℕ) × ℕ) × ℕ => p.1.1.2.take p.2 :=
      (Primrec.list_take.comp Primrec.snd
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
    have e : Computable fun p : ((List Bool × List ℕ) × ℕ) × ℕ =>
        ((p.1.1.1.take p.1.2, true, p.1.1.2.take p.2) : List Bool × Bool × List ℕ) :=
      Computable.pair e1 (Computable.pair (Computable.const true) e2)
    exact (hD.comp e).of_eq fun _ => rfl
  have r1 : Computable fun q : (List Bool × List ℕ) × ℕ => List.range (q.1.2.length + 1) :=
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.fst)))).to_comp
  have r2 : Computable fun q : List Bool × List ℕ => List.range (q.2.length + 1) :=
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))).to_comp
  have hin : Computable₂ fun (q : List Bool × List ℕ) (j : ℕ) =>
      (List.range (q.2.length + 1)).any fun i => D (q.1.take j) true (q.2.take i) :=
    computable_list_any (f := fun q : (List Bool × List ℕ) × ℕ => List.range (q.1.2.length + 1))
      r1 h3
  exact computable_list_any (f := fun q : List Bool × List ℕ => List.range (q.2.length + 1)) r2 hin

#print axioms Describability.Oracle.computable_hitB

-- Auxiliary lemma for the relativized results; no separate counterpart in the paper (formalization tool).
theorem computable_singleSearch {D : List Bool → Bool → List ℕ → Bool}
    (hD : Computable fun p : List Bool × Bool × List ℕ => D p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × Bool × List ℕ => singleSearch D p.1 p.2.1 p.2.2 := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have h0 : Computable fun q : (ℕ × Bool × List ℕ) × List Bool =>
      decide (q.2.getD q.1.1 false = q.1.2.1) :=
    (Primrec.eq.decide.comp ((Primrec.list_getD false).comp Primrec.snd
      (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have h0' : Computable fun q : (ℕ × Bool × List ℕ) × List Bool => hitB D q.2 q.1.2.2 :=
    (computable_hitB hD).comp Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have h1 : Computable₂ fun (t : ℕ × Bool × List ℕ) (s : List Bool) =>
      decide (s.getD t.1 false = t.2.1) || hitB D s t.2.2 := hor.comp h0 h0'
  have hw : Computable fun t : ℕ × Bool × List ℕ => allLists t.2.2.length :=
    computable_allLists.comp (Computable.list_length.comp (Computable.snd.comp Computable.snd))
  have hk : Computable fun t : ℕ × Bool × List ℕ => decide (t.1 < t.2.2.length) :=
    (Primrec.nat_lt.decide.comp Primrec.fst (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.snd))).to_comp
  exact hand.comp hk (computable_list_all hw h1)

#print axioms Describability.Oracle.computable_singleSearch

/-- In the paper: Lemma 8 relativized, for a single behaviour: if an x-judge surely refutes {χ} in
Cantor space, then χ is computable from x.

The proof is the compactness argument of Lemma 8: χ(k) = b as soon as every word with another
k-th bit is refuted. -/
theorem recFn_of_singleton {x : ℕ → ℕ} {χ : Cantor}
    (h : EffSurelyRefutableRel x ({χ} : Set Cantor)) : RecFn x χ := by
  obtain ⟨M, ⟨D, hD, hs⟩, hM⟩ := h
  refine ⟨singleSearch D, computable_singleSearch hD, fun k b => ?_⟩
  have hnever : ∀ n, M (prefN χ n) ≠ true := fun n hn => (hM χ).2 ⟨n, hn⟩ rfl
  have hDM : ∀ l L, D l true (prefN x L) = true → M l = true := fun l L hL => (hs l true).2 ⟨L, hL⟩
  simp only [singleSearch, hitB, Bool.and_eq_true, decide_eq_true_eq, length_prefN, List.all_eq_true,
    mem_allLists, Bool.or_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro rfl
    -- the open cover: what is refuted (or has the right bit) within L
    let U : ℕ → Set Cantor := fun L => {ω | ω k = χ k} ∪ ⋃ j ≤ L, ⋃ i ≤ L,
      {ω | D (pref ω j) true (prefN x i) = true}
    have hUo : ∀ L, IsOpen (U L) := fun L => by
      refine IsOpen.union ?_ ?_
      · exact (isOpen_discrete ({χ k} : Set Bool)).preimage (continuous_apply (A := fun _ => Bool) k)
      · exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun i =>
          isOpen_iUnion fun _ => isOpen_pref j fun l => D l true (prefN x i) = true
    have hUm : Monotone U := by
      intro L L' hL ω hω
      rcases hω with h | h
      · exact Or.inl h
      · right
        simp only [mem_iUnion] at h ⊢
        obtain ⟨j, hj, i, hi, h⟩ := h
        exact ⟨j, hj.trans hL, i, hi.trans hL, h⟩
    have hcov : (univ : Set Cantor) ⊆ ⋃ L, U L := by
      intro ω _
      by_cases hω : ω k = χ k
      · exact mem_iUnion.2 ⟨0, Or.inl hω⟩
      · have hne : ω ∉ ({χ} : Set Cantor) := fun h => hω (by rw [mem_singleton_iff.1 h])
        obtain ⟨n, hn⟩ := (hM ω).1 hne
        obtain ⟨i, hi⟩ := (hs _ true).1 hn
        refine mem_iUnion.2 ⟨max n i, Or.inr ?_⟩
        simp only [mem_iUnion]
        exact ⟨n, le_max_left _ _, i, le_max_right _ _, hi⟩
    obtain ⟨L₀, hL₀⟩ := isCompact_univ.elim_directed_cover U hUo hcov hUm.directed_le
    refine ⟨max L₀ (k + 1), by omega, fun s hsl => ?_⟩
    have hkL : k < s.length := by omega
    rcases hUm (le_max_left L₀ (k + 1)) (hL₀ (mem_univ (ext0 s))) with h | h
    · exact Or.inl h
    · right
      simp only [mem_iUnion] at h
      obtain ⟨j, hj, i, hi, h⟩ := h
      refine ⟨j, by omega, i, by omega, ?_⟩
      rw [take_prefN x hi, ← pref_ext0 s (by omega)]
      exact h
  · rintro ⟨L, hk, hall⟩
    rcases hall (pref χ L) (length_pref χ L) with h | ⟨j, hj, i, hi, h⟩
    · rw [← h, getD_pref χ hk]
    · rw [take_pref χ (by omega), take_prefN x (by omega)] at h
      exact absurd (hDM _ _ h) (hnever j)

#print axioms Describability.Oracle.recFn_of_singleton

/-- In the paper: Section 5.3, the oracle needed for KK_f, sure refutation: in Cantor space the
hypothesis {χ} is surely refutable by an x-judge exactly when χ is computable from x. For the
judge without an oracle this is Corollary 10 for KK_f. (Only a judge at least as strong as χ
recognizes χ.) -/
theorem singleton_refutable_iff (x : ℕ → ℕ) (χ : Cantor) :
    EffSurelyRefutableRel x ({χ} : Set Cantor) ↔ RecFn x χ := by
  refine ⟨recFn_of_singleton, fun ⟨D, hD, hs⟩ => ?_⟩
  -- the judge says "no" when the last observed bit differs from χ
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  let M : List Bool → Bool := fun l => !decide (l.length = 0) &&
    !decide (χ (l.length - 1) = l.getD (l.length - 1) false)
  have hlast : Computable fun l : List Bool => l.length - 1 :=
    (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)).to_comp
  have hχ : RecFn x fun l : List Bool => χ (l.length - 1) := RecFn.comp ⟨D, hD, hs⟩ hlast
  have hF : Computable₂ fun (l : List Bool) (b : Bool) => !decide (l.length = 0) &&
      !decide (b = l.getD (l.length - 1) false) := by
    have h1 : Primrec fun p : List Bool × Bool => !decide (p.1.length = 0) :=
      Primrec.not.comp (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.const 0))
    have h2 : Primrec fun p : List Bool × Bool => !decide (p.2 = p.1.getD (p.1.length - 1) false) :=
      Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd ((Primrec.list_getD false).comp
        Primrec.fst (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst)
          (Primrec.const 1))))
    exact hand.comp h1.to_comp h2.to_comp
  refine ⟨M, hχ.map_bool hF, fun ω => ?_⟩
  simp only [mem_singleton_iff, M, length_prefN, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro hne
    obtain ⟨n, hn⟩ : ∃ n, ω n ≠ χ n := Function.ne_iff.1 hne
    refine ⟨n + 1, by omega, fun h => hn ?_⟩
    have e : (prefN ω (n + 1)).getD n false = ω n := getD_pref ω (Nat.lt_succ_self n)
    simp only [Nat.add_sub_cancel] at h
    rw [h, e]
  · rintro ⟨n, hn, h⟩ rfl
    refine h ?_
    exact (getD_pref ω (by omega : n - 1 < n)).symm

#print axioms Describability.Oracle.singleton_refutable_iff

-- Auxiliary lemma for the relativized results; no separate counterpart in the paper (formalization tool).
/-- Relative computability is closed under bounded universal quantification. -/
theorem RecFn.forall_lt {β : Type*} [Primcodable β] {x : ℕ → ℕ} {g : β × ℕ → Bool}
    (hg : RecFn x g) {m : β → ℕ} (hm : Computable m) :
    RecFn x fun b => (List.range (m b)).all fun i => g (b, i) := by
  obtain ⟨D, hD, hs⟩ := hg
  have hc : ∀ v : Bool, Computable₂ fun (q : (β × Bool × List ℕ) × ℕ) (j : ℕ) =>
      D (q.1.1, q.2) v (q.1.2.2.take j) := fun v => by
    have e1 : Computable fun q : ((β × Bool × List ℕ) × ℕ) × ℕ => (q.1.1.1, q.1.2) :=
      Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    have e2 : Computable fun q : ((β × Bool × List ℕ) × ℕ) × ℕ => q.1.1.2.2.take q.2 :=
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.fst.comp Primrec.fst)))).to_comp
    have e : Computable fun q : ((β × Bool × List ℕ) × ℕ) × ℕ =>
        (((q.1.1.1, q.1.2), v, q.1.1.2.2.take q.2) : (β × ℕ) × Bool × List ℕ) :=
      Computable.pair e1 (Computable.pair (Computable.const v) e2)
    exact (hD.comp e).of_eq fun _ => rfl
  have r1 : Computable fun q : (β × Bool × List ℕ) × ℕ => List.range (q.1.2.2.length + 1) :=
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst))))).to_comp
  have r2 : Computable fun p : β × Bool × List ℕ => List.range (m p.1) :=
    Primrec.list_range.to_comp.comp (hm.comp Computable.fst)
  have hin : ∀ v : Bool, Computable₂ fun (p : β × Bool × List ℕ) (i : ℕ) =>
      (List.range (p.2.2.length + 1)).any fun j => D (p.1, i) v (p.2.2.take j) := fun v =>
    computable_list_any
      (f := fun q : (β × Bool × List ℕ) × ℕ => List.range (q.1.2.2.length + 1)) r1 (hc v)
  have hyes := computable_list_all (f := fun p : β × Bool × List ℕ => List.range (m p.1)) r2
    (hin true)
  have hno := computable_list_any (f := fun p : β × Bool × List ℕ => List.range (m p.1)) r2
    (hin false)
  refine ⟨fun b v σ => bif v then
      (List.range (m b)).all fun i => (List.range (σ.length + 1)).any fun j =>
        D (b, i) true (σ.take j)
    else (List.range (m b)).any fun i => (List.range (σ.length + 1)).any fun j =>
        D (b, i) false (σ.take j),
    Computable.cond (Computable.fst.comp Computable.snd) hyes hno, fun b v => ?_⟩
  cases v
  · simp only [List.all_eq_false, Bool.cond_false, List.any_eq_true, List.mem_range, length_prefN,
      Bool.not_eq_true]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨L, hL⟩ := (hs _ _).1 h
      exact ⟨L, i, hi, L, by omega, by rwa [take_prefN x le_rfl]⟩
    · rintro ⟨L, i, hi, j, hj, h⟩
      rw [take_prefN x (by omega)] at h
      exact ⟨i, hi, (hs _ _).2 ⟨j, h⟩⟩
  · simp only [List.all_eq_true, Bool.cond_true, List.any_eq_true, List.mem_range, length_prefN]
    constructor
    · intro h
      have hc : ∀ i, ∃ L, i < m b → D (b, i) true (prefN x L) = true := fun i => by
        by_cases hi : i < m b
        · obtain ⟨L, hL⟩ := (hs _ _).1 (h i hi)
          exact ⟨L, fun _ => hL⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose L hL using hc
      refine ⟨(Finset.range (m b)).sup L, fun i hi => ⟨L i, ?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := L) (Finset.mem_range.2 hi))
      · rw [take_prefN x (Finset.le_sup (f := L) (Finset.mem_range.2 hi))]
        exact hL i hi
    · rintro ⟨L, h⟩ i hi
      obtain ⟨j, hj, h⟩ := h i hi
      rw [take_prefN x (by omega)] at h
      exact (hs _ _).2 ⟨j, h⟩

#print axioms Describability.Oracle.RecFn.forall_lt

/-- What an x-judge surely refutes, an x-judge also verifies in the limit (Π⁰₁(x) ⊆ Σ⁰₂(x)): say
"yes" as long as no initial segment has been refuted. -/
theorem limitRel_of_refutableRel {α : Type*} [Primcodable α] {x : ℕ → ℕ} {H : Set (ℕ → α)}
    (hH : EffSurelyRefutableRel x H) : EffLimitVerifiableRel x H := by
  obtain ⟨M, hM, hs⟩ := hH
  have htk : Computable fun p : List α × ℕ => p.1.take p.2 :=
    (Primrec.list_take.comp Primrec.snd Primrec.fst).to_comp
  have hg : RecFn x fun p : List α × ℕ => !M (p.1.take p.2) :=
    (hM.comp htk).map_bool (F := fun _ b => !b) (Primrec.not.comp Primrec.snd).to_comp
  refine ⟨_, hg.forall_lt (m := fun l => l.length + 1)
    (Primrec.succ.comp Primrec.list_length).to_comp, fun y => ?_⟩
  simp only [List.all_eq_true, List.mem_range, length_prefN, Bool.not_eq_true']
  constructor
  · intro hy
    refine ⟨0, fun t _ j hj => ?_⟩
    rw [take_prefN y (by omega)]
    by_contra h
    exact (hs y).2 ⟨j, by simpa using h⟩ hy
  · rintro ⟨s, h⟩
    by_contra hy
    obtain ⟨n, hn⟩ := (hs y).1 hy
    have := h (max s n) (le_max_left _ _) n (by omega)
    rw [take_prefN y (le_max_right _ _), hn] at this
    exact Bool.noConfusion this

#print axioms Describability.Oracle.limitRel_of_refutableRel

/-- In the paper: Section 5.3, the oracle needed for KK_f, verification in the limit: in Cantor
space the same answer, χ ≤_T x. -/
theorem singleton_limit_iff (x : ℕ → ℕ) (χ : Cantor) :
    EffLimitVerifiableRel x ({χ} : Set Cantor) ↔ RecFn x χ := by
  refine ⟨fun h => ?_, fun h => limitRel_of_refutableRel ((singleton_refutable_iff x χ).2 h)⟩
  obtain ⟨H', hsub, hne, hH'⟩ := exists_refutable_subset h (singleton_nonempty χ)
  rw [(subset_singleton_iff_eq.1 hsub).resolve_left hne.ne_empty] at hH'
  exact recFn_of_singleton hH'

#print axioms Describability.Oracle.singleton_limit_iff

/-! ## Theorem 9 relativized -/

/-- In the paper: Theorem 9 relativized, sure refutation: a nonempty hypothesis that an x-judge
surely refutes and that contains nothing computable from x has the cardinality of the continuum.
(For x computable this is Theorem 9.) -/
theorem thm9_rel_refutable {x : ℕ → ℕ} {H : Set Cantor} (hH : EffSurelyRefutableRel x H)
    (hne : H.Nonempty) (hx : ∀ ω ∈ H, ¬ RecFn x ω) : Cardinal.mk H = Cardinal.continuum := by
  obtain ⟨M, hM, hs⟩ := hH
  have hHC : H = C fun l => !M l := by
    ext ω
    have h1 := hs ω
    simp only [C, mem_ofPred_eq, Bool.not_eq_true']
    constructor
    · intro h n
      by_contra hc
      exact h1.2 ⟨n, Bool.not_eq_false _ ▸ hc⟩ h
    · intro h
      by_contra hω
      obtain ⟨n, hn⟩ := h1.1 hω
      exact absurd hn (by simp only [Bool.not_eq_true]; exact h n)
  refine thm9_core' H (hHC ▸ isClosed_C _) hne fun χ hχ n hiso => hx χ hχ ?_
  -- H ∩ [χ↾n] = {χ} is refutable relative to x as well
  refine recFn_of_singleton ⟨fun l => M l || !decide (l.take n = (pref χ n).take l.length), ?_,
    fun ω => ?_⟩
  · have hF : Computable₂ fun (l : List Bool) (b : Bool) =>
        b || !decide (l.take n = (pref χ n).take l.length) :=
      ((Primrec.dom_bool₂ fun a b : Bool => a || !b).comp Primrec.snd (Primrec.eq.decide.comp
        (Primrec.list_take.comp (Primrec.const n) Primrec.fst)
        (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst)
          (Primrec.const (pref χ n))))).to_comp
    exact hM.map_bool hF
  · have hT : ∀ L, (pref ω L).take n = (pref χ n).take L ↔
        pref ω (min n L) = pref χ (min n L) := fun L => by
      rcases le_total n L with h | h
      · rw [take_pref ω h, Nat.min_eq_left h, List.take_of_length_le (by simp [pref, h])]
      · rw [take_pref χ h, Nat.min_eq_right h, List.take_of_length_le (by simp [pref, h])]
    have hmem : ω ∉ ({χ} : Set Cantor) ↔ ω ∉ H ∨ pref ω n ≠ pref χ n := by
      rw [← hiso, mem_inter_iff, not_and_or, ← pref_eq_iff_mem_cylinder]
    rw [hmem, hs]
    simp only [length_prefN, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro (⟨L, hL⟩ | h)
      · exact ⟨L, Or.inl hL⟩
      · refine ⟨n, Or.inr fun h' => h ?_⟩
        have := (hT n).1 h'
        rwa [Nat.min_self] at this
    · rintro ⟨L, hL | h⟩
      · exact Or.inl ⟨L, hL⟩
      · refine Or.inr fun h' => h ((hT L).2 ?_)
        rw [← take_pref ω (Nat.min_le_left n L), ← take_pref χ (Nat.min_le_left n L), h']

#print axioms Describability.Oracle.thm9_rel_refutable

/-- In the paper: Theorem 9 relativized, verification in the limit. -/
theorem thm9_rel_limit {x : ℕ → ℕ} {H : Set Cantor} (hH : EffLimitVerifiableRel x H)
    (hne : H.Nonempty) (hx : ∀ ω ∈ H, ¬ RecFn x ω) : Cardinal.mk H = Cardinal.continuum := by
  obtain ⟨H', hsub, hne', hH'⟩ := exists_refutable_subset hH hne
  refine le_antisymm (mk_le_continuum H) ?_
  rw [← thm9_rel_refutable hH' hne' fun ω hω => hx ω (hsub hω)]
  exact Cardinal.mk_le_mk_of_subset hsub

#print axioms Describability.Oracle.thm9_rel_limit

end Describability.Oracle
