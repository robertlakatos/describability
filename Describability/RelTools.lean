import Describability.OracleThm14

/-!
# Closure properties of computability from an oracle

Formalization tools for the fifteenth round (`MachineSide.lean`, `HighOracle.lean`); nothing here
has a separate counterpart in the paper. `RecFn x g` (g ≤_T x) is defined in `Oracle.lean` by the
graph of g being Σ⁰₁ in x. Here Σ⁰₁-in-x predicates get a name (`Sig x P`) and their closure
properties, from which we obtain for `RecFn`: post-processing (`RecFn.map`), unbounded search
(`RecFn.choice`) and iteration (`RecFn.iterate`).
-/

namespace Describability.Oracle

open Set
open Describability.CantorSpace Describability.Interactive Describability.Normal

/-! ## Unbounded search without an oracle -/

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- Unbounded search: a computable relation that is total has a computable choice function. -/
theorem exists_computable_choice {β γ : Type*} [Primcodable β] [Primcodable γ]
    {P : β → γ → Bool} (hP : Computable₂ P) (h : ∀ b, ∃ c, P b c = true) :
    ∃ f : β → γ, Computable f ∧ ∀ b, P b (f b) = true := by
  let g : β → ℕ → Option γ := fun b n =>
    (Encodable.decode (α := γ) n).bind fun c => bif P b c then some c else none
  have hg : Computable₂ g := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    exact Computable.cond (hP.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.option_some.comp Computable.snd) (Computable.const none)
  have hgs : ∀ b n c, c ∈ g b n → P b c = true := by
    intro b n c hc
    obtain ⟨c', -, h2⟩ := Option.mem_bind_iff.1 hc
    cases hP' : P b c' <;> rw [hP'] at h2
    · simp at h2
    · simp only [Bool.cond_true, Option.mem_def, Option.some.injEq] at h2
      rw [← h2]; exact hP'
  have hdom : ∀ b, (Nat.rfindOpt (g b)).Dom := fun b => by
    rw [Nat.rfindOpt_dom]
    obtain ⟨c, hc⟩ := h b
    exact ⟨Encodable.encode c, c, by simp [g, hc]⟩
  refine ⟨fun b => (Nat.rfindOpt (g b)).get (hdom b),
    (Partrec.rfindOpt hg).of_eq_tot fun b => Part.get_mem _, fun b => ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom b))
  exact hgs b n _ hn

#print axioms Describability.Oracle.exists_computable_choice

/-! ## Σ⁰₁ in the oracle -/

section Sig

variable {β γ δ : Type*} [Primcodable β] [Primcodable γ] [Primcodable δ]

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem op_of_dec {q : γ → Bool} (hq : Computable q) : Op fun c (_ : ℕ → ℕ) => q c = true :=
  Op.atom (E := fun c _ => q c) (hq.comp Computable.fst) (Computable.const 0)

#print axioms Describability.Oracle.op_of_dec

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem op_ball {R : γ × ℕ → (ℕ → ℕ) → Prop} (hR : Op R) {n : γ → ℕ} (hn : Computable n) :
    Op fun c h => ∀ i < n c, R (c, i) h := by
  obtain ⟨ℓ, D, hℓ, hD, hs⟩ := hR
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  let chk : γ → ℕ → List ℕ → Bool := fun c N σ => (List.range (n c)).all fun i =>
    (List.range (N + 1)).any fun t => decide (ℓ (c, i) t ≤ N) && D (c, i) t (σ.take (ℓ (c, i) t))
  refine ⟨fun _ N => N, chk, Computable.snd, ?_, fun c h => ?_⟩
  · have c1 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ => ((p.1.1.1, p.1.2) : γ × ℕ) :=
      Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    have c2 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ => ℓ (p.1.1.1, p.1.2) p.2 :=
      hℓ.comp c1 Computable.snd
    have cN : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have cσ : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have ht : Primrec₂ fun (n : ℕ) (σ : List ℕ) => σ.take n := Primrec.list_take
    have c5 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ =>
        p.1.1.2.2.take (ℓ (p.1.1.1, p.1.2) p.2) := ht.to_comp.comp c2 cσ
    have e1 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ =>
        ((p.2, p.1.1.2.2.take (ℓ (p.1.1.1, p.1.2) p.2)) : ℕ × List ℕ) :=
      Computable.pair Computable.snd c5
    have e2 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ => (((p.1.1.1, p.1.2), p.2,
        p.1.1.2.2.take (ℓ (p.1.1.1, p.1.2) p.2)) : (γ × ℕ) × ℕ × List ℕ) :=
      Computable.pair c1 e1
    have c6 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ =>
        D (p.1.1.1, p.1.2) p.2 (p.1.1.2.2.take (ℓ (p.1.1.1, p.1.2) p.2)) := by
      have e3 := Computable.comp hD e2
      exact e3
    have c7 : Computable fun p : ((γ × ℕ × List ℕ) × ℕ) × ℕ =>
        decide (ℓ (p.1.1.1, p.1.2) p.2 ≤ p.1.1.2.1) := Primrec.nat_le.decide.to_comp.comp c2 cN
    have c3 : Computable₂ fun (p : (γ × ℕ × List ℕ) × ℕ) (t : ℕ) =>
        decide (ℓ (p.1.1, p.2) t ≤ p.1.2.1) &&
          D (p.1.1, p.2) t (p.1.2.2.take (ℓ (p.1.1, p.2) t)) :=
      Computable₂.comp hand c7 c6
    have c4 : Computable₂ fun (p : γ × ℕ × List ℕ) (i : ℕ) => (List.range (p.2.1 + 1)).any fun t =>
        decide (ℓ (p.1, i) t ≤ p.2.1) && D (p.1, i) t (p.2.2.take (ℓ (p.1, i) t)) :=
      computable_list_any (f := fun p : (γ × ℕ × List ℕ) × ℕ => List.range (p.1.2.1 + 1))
        ((Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp
          (Primrec.snd.comp Primrec.fst)))).to_comp) c3
    exact computable_list_all (f := fun p : γ × ℕ × List ℕ => List.range (n p.1))
      (Primrec.list_range.to_comp.comp (hn.comp Computable.fst)) c4
  · simp only [chk, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hs]
    constructor
    · intro H
      choose! t ht using H
      refine ⟨(Finset.range (n c)).sup fun i => max (t i) (ℓ (c, i) (t i)), fun i hi => ?_⟩
      have hle := Finset.le_sup (f := fun i => max (t i) (ℓ (c, i) (t i))) (Finset.mem_range.2 hi)
      refine ⟨t i, by omega, by omega, ?_⟩
      rw [take_prefN _ (by omega)]
      exact ht i hi
    · rintro ⟨N, hN⟩ i hi
      obtain ⟨t, -, h1, h2⟩ := hN i hi
      rw [take_prefN _ h1] at h2
      exact ⟨t, h2⟩

#print axioms Describability.Oracle.op_ball

/-- P is Σ⁰₁ in the oracle x. -/
def Sig (x : ℕ → ℕ) (P : γ → Prop) : Prop :=
  ∃ R : γ → (ℕ → ℕ) → Prop, Op R ∧ ∀ c, P c ↔ R c x

variable {x : ℕ → ℕ}

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.of_iff {P P' : γ → Prop} (h : Sig x P) (he : ∀ c, P' c ↔ P c) : Sig x P' :=
  let ⟨_, hR, hs⟩ := h; ⟨_, hR, fun c => (he c).trans (hs c)⟩

#print axioms Describability.Oracle.Sig.of_iff

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.comp {P : γ → Prop} (h : Sig x P) {f : β → γ} (hf : Computable f) :
    Sig x fun b => P (f b) :=
  let ⟨_, hR, hs⟩ := h; ⟨_, hR.comp hf, fun b => hs (f b)⟩

#print axioms Describability.Oracle.Sig.comp

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.dec {q : γ → Bool} (hq : Computable q) : Sig x fun c => q c = true :=
  ⟨_, op_of_dec hq, fun _ => Iff.rfl⟩

#print axioms Describability.Oracle.Sig.dec

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.and {P Q : γ → Prop} (hP : Sig x P) (hQ : Sig x Q) : Sig x fun c => P c ∧ Q c :=
  let ⟨_, h1, s1⟩ := hP; let ⟨_, h2, s2⟩ := hQ
  ⟨_, h1.and h2, fun c => and_congr (s1 c) (s2 c)⟩

#print axioms Describability.Oracle.Sig.and

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.or {P Q : γ → Prop} (hP : Sig x P) (hQ : Sig x Q) : Sig x fun c => P c ∨ Q c :=
  let ⟨_, h1, s1⟩ := hP; let ⟨_, h2, s2⟩ := hQ
  ⟨_, h1.or h2, fun c => or_congr (s1 c) (s2 c)⟩

#print axioms Describability.Oracle.Sig.or

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.existsNat {P : γ × ℕ → Prop} (hP : Sig x P) : Sig x fun c => ∃ m, P (c, m) :=
  let ⟨_, h1, s1⟩ := hP; ⟨_, h1.exists, fun c => exists_congr fun m => s1 (c, m)⟩

#print axioms Describability.Oracle.Sig.existsNat

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.exists [Inhabited β] {P : γ × β → Prop} (hP : Sig x P) :
    Sig x fun c => ∃ b, P (c, b) := by
  have hf : Computable fun p : γ × ℕ =>
      ((p.1, (Encodable.decode (α := β) p.2).getD default) : γ × β) :=
    Computable.pair Computable.fst (Primrec.option_getD.to_comp.comp
      (Computable.decode.comp Computable.snd) (Computable.const default))
  refine (hP.comp hf).existsNat.of_iff fun c => ?_
  exact ⟨fun ⟨b, hb⟩ => ⟨Encodable.encode b, by simpa using hb⟩, fun ⟨m, hm⟩ => ⟨_, hm⟩⟩

#print axioms Describability.Oracle.Sig.exists

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem Sig.ball {P : γ × ℕ → Prop} (hP : Sig x P) {n : γ → ℕ} (hn : Computable n) :
    Sig x fun c => ∀ i < n c, P (c, i) :=
  let ⟨_, h1, s1⟩ := hP
  ⟨_, op_ball h1 hn, fun c => forall₂_congr fun i _ => s1 (c, i)⟩

#print axioms Describability.Oracle.Sig.ball

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- Normal form: a Σ⁰₁-in-x predicate is witnessed on an initial segment of x. -/
theorem sig_iff {P : γ → Prop} : Sig x P ↔
    ∃ D : γ → List ℕ → Bool, Computable₂ D ∧ ∀ c, P c ↔ ∃ L, D c (prefN x L) = true := by
  constructor
  · rintro ⟨R, ⟨ℓ, D, hℓ, hD, hs⟩, h⟩
    have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
    refine ⟨fun c σ => (List.range (σ.length + 1)).any fun t =>
      decide (ℓ c t ≤ σ.length) && D c t (σ.take (ℓ c t)), ?_, fun c => ?_⟩
    · have cc : Computable fun p : (γ × List ℕ) × ℕ => p.1.1 :=
        Computable.fst.comp Computable.fst
      have cσ : Computable fun p : (γ × List ℕ) × ℕ => p.1.2 :=
        Computable.snd.comp Computable.fst
      have c2 : Computable fun p : (γ × List ℕ) × ℕ => ℓ p.1.1 p.2 := hℓ.comp cc Computable.snd
      have c3 : Computable₂ fun (p : γ × List ℕ) (t : ℕ) =>
          decide (ℓ p.1 t ≤ p.2.length) && D p.1 t (p.2.take (ℓ p.1 t)) :=
        hand.comp (Primrec.nat_le.decide.to_comp.comp c2 (Computable.list_length.comp cσ))
          (hD.comp (Computable.pair cc (Computable.pair Computable.snd
            (Primrec.list_take.to_comp.comp c2 cσ))))
      exact computable_list_any (f := fun p : γ × List ℕ => List.range (p.2.length + 1))
        ((Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
          Primrec.snd))).to_comp) c3
    · rw [h, hs]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        length_prefN]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨max t (ℓ c t), t, by omega, by omega, ?_⟩
        rwa [take_prefN _ (by omega)]
      · rintro ⟨L, t, -, h1, h2⟩
        rw [take_prefN _ h1] at h2
        exact ⟨t, h2⟩
  · rintro ⟨D, hD, h⟩
    refine ⟨fun c h => ∃ L, D c (prefN h L) = true, ?_, h⟩
    exact Op.exists (R := fun p h => D p.1 (prefN h p.2) = true)
      (Op.atom (E := fun (p : γ × ℕ) σ => D p.1 σ)
        (hD.comp (Computable.fst.comp Computable.fst) Computable.snd) Computable.snd)

#print axioms Describability.Oracle.sig_iff

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- g ≤_T x exactly if the graph of g is Σ⁰₁ in x. -/
theorem recFn_iff_sig {g : β → γ} : RecFn x g ↔ Sig x fun p : β × γ => g p.1 = p.2 := by
  rw [sig_iff]
  constructor
  · rintro ⟨D, hD, h⟩
    exact ⟨fun p σ => D p.1 p.2 σ, hD.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        Computable.snd)), fun p => h p.1 p.2⟩
  · rintro ⟨D, hD, h⟩
    exact ⟨fun b c σ => D (b, c) σ, hD.comp (Computable.pair Computable.fst
      (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd),
      fun b c => h (b, c)⟩

#print axioms Describability.Oracle.recFn_iff_sig

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- The value of an x-computable function at a computable place, compared with a computable value. -/
theorem RecFn.sigEq {g : β → γ} (hg : RecFn x g) {f : δ → β} (hf : Computable f) {v : δ → γ}
    (hv : Computable v) : Sig x fun d => g (f d) = v d :=
  (recFn_iff_sig.1 hg).comp (f := fun d => (f d, v d)) (Computable.pair hf hv)

#print axioms Describability.Oracle.RecFn.sigEq

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
theorem computable_decEq {f g : δ → β} [DecidableEq β] (hf : Computable f) (hg : Computable g) :
    Computable fun d => decide (f d = g d) :=
  (Primrec.eq.decide.to_comp.comp hf hg).of_eq fun _ => by simp

#print axioms Describability.Oracle.computable_decEq

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- Computable post-processing. -/
theorem RecFn.map [Inhabited γ] {g : β → γ} (hg : RecFn x g) {F : β → γ → δ}
    (hF : Computable₂ F) : RecFn x fun b => F b (g b) := by
  classical
  rw [recFn_iff_sig]
  have h1 : Sig x fun p : (β × δ) × γ => g p.1.1 = p.2 :=
    hg.sigEq (Computable.fst.comp Computable.fst) Computable.snd
  have h2 : Sig x fun p : (β × δ) × γ => decide (F p.1.1 p.2 = p.1.2) = true :=
    Sig.dec (computable_decEq (hF.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.snd.comp Computable.fst))
  refine (h1.and h2).exists.of_iff fun p => ?_
  simp

#print axioms Describability.Oracle.RecFn.map

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- Unbounded search relative to x. -/
theorem RecFn.choice [Inhabited γ] {P : β × γ → Bool} (hP : RecFn x P)
    (h : ∀ b, ∃ c, P (b, c) = true) : ∃ f : β → γ, RecFn x f ∧ ∀ b, P (b, f b) = true := by
  classical
  let dc : ℕ → γ := fun j => (Encodable.decode (α := γ) j).getD default
  have hdc : Computable dc := Primrec.option_getD.to_comp.comp Computable.decode
    (Computable.const default)
  have hex : ∀ b, ∃ j, P (b, dc j) = true := fun b => by
    obtain ⟨c, hc⟩ := h b
    exact ⟨Encodable.encode c, by simpa [dc] using hc⟩
  refine ⟨fun b => dc (Nat.find (hex b)), ?_, fun b => Nat.find_spec (hex b)⟩
  rw [recFn_iff_sig]
  have h1 : Sig x fun p : (β × γ) × ℕ => P (p.1.1, dc p.2) = true :=
    hP.sigEq (Computable.pair (Computable.fst.comp Computable.fst) (hdc.comp Computable.snd))
      (Computable.const true)
  have h2 : Sig x fun p : (β × γ) × ℕ => ∀ i < p.2, P (p.1.1, dc i) = false :=
    Sig.ball (P := fun q : ((β × γ) × ℕ) × ℕ => P (q.1.1.1, dc q.2) = false)
      (hP.sigEq (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (hdc.comp Computable.snd)) (Computable.const false)) Computable.snd
  have h3 : Sig x fun p : (β × γ) × ℕ => decide (dc p.2 = p.1.2) = true :=
    Sig.dec (computable_decEq (hdc.comp Computable.snd) (Computable.snd.comp Computable.fst))
  refine ((h1.and h2).and h3).existsNat.of_iff fun p => ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro hp
    exact ⟨_, ⟨Nat.find_spec (hex p.1), fun i hi => by simpa using Nat.find_min (hex p.1) hi⟩, hp⟩
  · rintro ⟨j, ⟨hj, hmin⟩, hp⟩
    have : Nat.find (hex p.1) = j :=
      (Nat.find_eq_iff _).2 ⟨hj, fun i hi => by simp [hmin i hi]⟩
    rw [this]; exact hp

#print axioms Describability.Oracle.RecFn.choice

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- Iteration relative to x. -/
theorem RecFn.iterate [Inhabited β] {g : β → β} (hg : RecFn x g) (a : β) :
    RecFn x fun n : ℕ => g^[n] a := by
  classical
  rw [recFn_iff_sig]
  have hget : ∀ {k : ((ℕ × β) × List β) × ℕ → ℕ}, Computable k →
      Computable fun q : ((ℕ × β) × List β) × ℕ => q.1.2.getD (k q) default := fun hk =>
    (Primrec.list_getD default).to_comp.comp (Computable.snd.comp Computable.fst) hk
  have hget' : ∀ {k : (ℕ × β) × List β → ℕ}, Computable k →
      Computable fun q : (ℕ × β) × List β => q.2.getD (k q) default := fun hk =>
    (Primrec.list_getD default).to_comp.comp Computable.snd hk
  have h1 : Sig x fun p : (ℕ × β) × List β => ∀ i < p.1.1,
      g (p.2.getD i default) = p.2.getD (i + 1) default :=
    Sig.ball (P := fun q : ((ℕ × β) × List β) × ℕ =>
        g (q.1.2.getD q.2 default) = q.1.2.getD (q.2 + 1) default)
      (hg.sigEq (hget Computable.snd) (hget (Computable.succ.comp Computable.snd)))
      (Computable.fst.comp Computable.fst)
  have h2 : Sig x fun p : (ℕ × β) × List β => decide (p.2.getD 0 default = a) = true :=
    Sig.dec (computable_decEq (hget' (Computable.const 0)) (Computable.const a))
  have h3 : Sig x fun p : (ℕ × β) × List β => decide (p.2.getD p.1.1 default = p.1.2) = true :=
    Sig.dec (computable_decEq (hget' (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.fst))
  refine ((h1.and h2).and h3).exists.of_iff fun p => ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro hp
    have hG : ∀ i < p.1 + 1, ((List.range (p.1 + 1)).map fun i => g^[i] a).getD i default =
        g^[i] a := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    refine ⟨(List.range (p.1 + 1)).map fun i => g^[i] a, ⟨fun i hi => ?_, ?_⟩, ?_⟩
    · rw [hG i (by omega), hG (i + 1) (by omega), Function.iterate_succ_apply']
    · rw [hG 0 (by omega)]; rfl
    · rw [hG p.1 (by omega)]; exact hp
  · rintro ⟨τ, ⟨hstep, h0⟩, hp⟩
    have : ∀ i ≤ p.1, τ.getD i default = g^[i] a := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        rw [← hstep i (by omega), ih (by omega), Function.iterate_succ_apply']
    rw [← this p.1 le_rfl]; exact hp

#print axioms Describability.Oracle.RecFn.iterate

-- Auxiliary lemma (formalization tool); no separate counterpart in the paper.
/-- A computable oracle adds nothing. -/
theorem RecFn.computable [Inhabited γ] (hx : Computable x) {g : β → γ} (hg : RecFn x g) :
    Computable g := by
  obtain ⟨D, hD, h⟩ := hg
  have hP : Computable₂ fun (b : β) (c : γ × ℕ) => D b c.1 (prefN x c.2) :=
    hD.comp (Computable.pair Computable.fst (Computable.pair (Computable.fst.comp Computable.snd)
      ((computable_prefN hx).comp (Computable.snd.comp Computable.snd))))
  obtain ⟨f, hf, hfs⟩ := exists_computable_choice hP fun b => by
    obtain ⟨L, hL⟩ := (h b (g b)).1 rfl
    exact ⟨(g b, L), hL⟩
  exact (Computable.fst.comp hf).of_eq fun b => ((h b (f b).1).2 ⟨_, hfs b⟩).symm

#print axioms Describability.Oracle.RecFn.computable

/-- For the empty oracle, relative computability is computability. -/
theorem recFn_zero_iff [Inhabited γ] {g : β → γ} : RecFn (fun _ => 0) g ↔ Computable g :=
  ⟨RecFn.computable (Computable.const 0), RecFn.of_computable _⟩

#print axioms Describability.Oracle.recFn_zero_iff

end Sig

end Describability.Oracle
