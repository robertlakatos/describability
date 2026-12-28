import Describability.MachineSide

/-!
# Which oracles verify "the respondent is a machine"?

By `K_limitVerifiable` some method verifies K in the limit, by `K_not_effLimitVerifiable` no
computable one does. How much must a judge be able to do?

**Result** (`K_effLimitVerifiableRel_iff`). A judge with the oracle x verifies K in the limit
exactly if x is *high*: x′ ≥_T ∅″. For example the halting problem ∅′ suffices
(`K_verifiable_from_halting`), and a computable x does not (`not_high_of_computable`).

Label: we do not know whether it is new; we found no earlier source. Closely related and known:
Jockusch (1972): the recursive sets are uniformly recursive in x exactly if x′ ≥ ∅″ (as quoted in
Kjos-Hanssen, Stephan & Terwijn, arXiv:1712.05875, Theorem 13; Jockusch's paper itself was not
read). Our proof does not use it.

**Proof idea.**
* Necessity. Let P be a Π⁰₂ property of numbers, P(n) ⇔ ∀k ∃b R(n,k,b), and let P₀ be a nonempty
  Π⁰₁ class without computable members. Let T(n) be the class of the sequences whose k-th column
  obeys the restrictions of P₀ as long as no b with R(n,k,b) has turned up. If P(n), every column is
  freed at some stage and T(n) has a computable member. If not, some column lies in P₀ and T(n) has
  none. So P(n) ⇔ T(n) ∩ K ≠ ∅. If an x-judge verifies K, then K is a union of classes C_s that are
  Π⁰₁ in x, and by compactness "T(n) ∩ C_s ≠ ∅" is Π⁰₁ in x. So P is Σ⁰₂ in x. Applied to the
  complement of ∅″ this gives ∅″ ≤_T x′.
* Sufficiency. If ∅″ ≤_T x′, then "the program e is total" is Σ⁰₂ in x, and so is "some total
  program e computes ω".
-/

namespace Describability.HighOracle

open Set
open Describability.CantorSpace Describability.Interactive Describability.Oracle
open Describability.RandomJudge Describability.MachineSide Describability.Hyper
open Nat.Partrec (Code)

/-- x is high: x′ ≥_T ∅″. (`Jf` is the jump of `Hyperarithmetic1.lean`, `RecIn` is ≤_T.) -/
def High (x : ℕ → ℕ) : Prop := RecIn (Jf x) (Jf (Jf fun _ => 0))

section Sig2

variable {β γ : Type*} [Primcodable β] [Primcodable γ] {x : ℕ → ℕ}

/-- P is Σ⁰₂ in x: ∃a ¬Q(c, a) with Q Σ⁰₁ in x. -/
def Sig2 (x : ℕ → ℕ) (P : γ → Prop) : Prop :=
  ∃ Q : γ × ℕ → Prop, Sig x Q ∧ ∀ c, P c ↔ ∃ a, ¬ Q (c, a)

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem Sig2.of_iff {P P' : γ → Prop} (h : Sig2 x P) (he : ∀ c, P' c ↔ P c) : Sig2 x P' :=
  let ⟨Q, hQ, hs⟩ := h; ⟨Q, hQ, fun c => (he c).trans (hs c)⟩

#print axioms Describability.HighOracle.Sig2.of_iff

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem Sig2.comp {P : γ → Prop} (h : Sig2 x P) {f : β → γ} (hf : Computable f) :
    Sig2 x fun b => P (f b) :=
  let ⟨Q, hQ, hs⟩ := h
  ⟨fun p => Q (f p.1, p.2), hQ.comp (f := fun p : β × ℕ => (f p.1, p.2))
    (Computable.pair (hf.comp Computable.fst) Computable.snd), fun b => hs (f b)⟩

#print axioms Describability.HighOracle.Sig2.comp

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem Sig2.or {P P' : γ → Prop} (h : Sig2 x P) (h' : Sig2 x P') :
    Sig2 x fun c => P c ∨ P' c := by
  obtain ⟨Q, hQ, hs⟩ := h
  obtain ⟨Q', hQ', hs'⟩ := h'
  refine ⟨fun p => Q p ∧ Q' p, hQ.and hQ', fun c => ?_⟩
  simp only [hs, hs', not_and_or, exists_or]

#print axioms Describability.HighOracle.Sig2.or

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem Sig2.and_dec {P : γ → Prop} (h : Sig2 x P) {q : γ → Bool} (hq : Computable q) :
    Sig2 x fun c => q c = true ∧ P c := by
  obtain ⟨Q, hQ, hs⟩ := h
  refine ⟨fun p => (!q p.1) = true ∨ Q p, (Sig.dec ((Primrec.dom_bool _).to_comp.comp
    (hq.comp Computable.fst))).or hQ, fun c => ?_⟩
  simp only [hs, not_or, Bool.not_eq_true', Bool.not_eq_false]
  exact ⟨fun ⟨h1, a, h2⟩ => ⟨a, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨h1, a, h2⟩⟩

#print axioms Describability.HighOracle.Sig2.and_dec

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- Every Σ⁰₁-in-X predicate is many-one reducible to the jump of X. -/
theorem Sig.toJump {X : ℕ → ℕ} {P : γ → Prop} (h : Sig X P) :
    ∃ g : γ → ℕ, Computable g ∧ ∀ c, P c ↔ g c ∈ JumpSet X := by
  obtain ⟨D, hD, hs⟩ := sig_iff.1 h
  let F : ℕ → ℕ := fun z => (((Encodable.decode (α := γ) z.unpair.1).bind fun c =>
    (Encodable.decode (α := List ℕ) z.unpair.2).map fun σ => (D c σ).toNat)).getD 0
  have hF : Computable F := by
    have h1 : Computable fun z : ℕ => Encodable.decode (α := γ) z.unpair.1 :=
      Computable.decode.comp (Computable.fst.comp Computable.unpair)
    have h2 : Computable₂ fun (z : ℕ) (c : γ) =>
        (Encodable.decode (α := List ℕ) z.unpair.2).map fun σ => (D c σ).toNat :=
      Computable.option_map (Computable.decode.comp (Computable.snd.comp
        (Computable.unpair.comp Computable.fst))) ((Primrec.dom_bool _).to_comp.comp
          (hD.comp (Computable.snd.comp Computable.fst) Computable.snd))
    exact Primrec.option_getD.to_comp.comp (Computable.option_bind h1 h2) (Computable.const 0)
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  let D' : ℕ → List ℕ → Bool := fun y σ =>
    ((Encodable.decode (α := γ) y).map fun c => D c σ).getD false
  have hc : ∀ y σ, c₀.eval (Nat.pair y (Encodable.encode σ)) = Part.some (D' y σ).toNat := by
    intro y σ
    rw [hc₀]
    show Part.some (F _) = _
    simp only [F, D', Nat.unpair_pair, Encodable.encodek]
    cases Encodable.decode (α := γ) y <;> simp
  refine ⟨fun c => Nat.pair (Encodable.encode c₀) (Encodable.encode c),
    (Primrec₂.natPair.comp (Primrec.const _) Primrec.encode).to_comp, fun c => ?_⟩
  rw [hs, mem_jumpSet_iff hc]
  simp [D']

#print axioms Describability.HighOracle.Sig.toJump

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- Σ⁰₂ in X implies Σ⁰₁ in X′. -/
theorem Sig2.sigJump {X : ℕ → ℕ} {P : γ → Prop} (h : Sig2 X P) : Sig (Jf X) P := by
  obtain ⟨Q, hQ, hs⟩ := h
  obtain ⟨g, hg, hgs⟩ := Sig.toJump hQ
  have h1 : Sig (Jf X) fun p : γ × ℕ => Jf X (g p) = 0 :=
    (recFn_iff_recIn _ _ |>.2 (recIn_self (Jf X))).sigEq hg (Computable.const 0)
  refine h1.existsNat.of_iff fun c => ?_
  rw [hs]
  refine exists_congr fun a => ?_
  rw [hgs, Jf]
  split_ifs with h <;> simp [h]

#print axioms Describability.HighOracle.Sig2.sigJump

/-- Membership in the jump, seen on the segment σ of the oracle. -/
def jumpB (i : ℕ) (σ : List ℕ) : Bool := (List.range (σ.length + 1)).any fun L =>
  decide (Code.evaln σ.length (Denumerable.ofNat Code i.unpair.1)
    (Nat.pair i.unpair.2 (Encodable.encode (σ.take L))) = some 1)

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem jumpB_iff (X : ℕ → ℕ) (i : ℕ) : i ∈ JumpSet X ↔ ∃ t, jumpB i (prefN X t) = true := by
  simp only [JumpSet, mem_ofPred_eq, jumpB, length_prefN, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨L, s, h⟩
    refine ⟨max L s, L, by omega, ?_⟩
    rw [take_prefN _ (le_max_left _ _)]
    exact Code.evaln_mono (le_max_right L s) h
  · rintro ⟨t, L, hL, h⟩
    rw [take_prefN _ (by omega)] at h
    exact ⟨L, t, h⟩

#print axioms Describability.HighOracle.jumpB_iff

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem primrec_jumpB : Primrec₂ jumpB := by
  refine Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
    Primrec.snd))) ?_
  have hσ : Primrec fun p : (ℕ × List ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hi : Primrec fun p : (ℕ × List ℕ) × ℕ => p.1.1.unpair :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.eq.decide.comp (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair
    (Primrec.list_length.comp hσ) ((Primrec.ofNat Code).comp (Primrec.fst.comp hi)))
      (Primrec₂.natPair.comp (Primrec.snd.comp hi) (Primrec.encode.comp
        (Primrec.list_take.comp Primrec.snd hσ))))) (Primrec.const (some 1))

#print axioms Describability.HighOracle.primrec_jumpB

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem sig_jump (X : ℕ → ℕ) : Sig X fun i : ℕ => i ∈ JumpSet X :=
  sig_iff.2 ⟨jumpB, primrec_jumpB.to_comp, jumpB_iff X⟩

#print axioms Describability.HighOracle.sig_jump

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- Σ⁰₁ in X′ implies Σ⁰₂ in X. The number a codes a segment τ of X′ and a stage w by which all
elements of X′ in τ have turned up. -/
theorem Sig.sig2 {X : ℕ → ℕ} {P : γ → Prop} (h : Sig (Jf X) P) : Sig2 X P := by
  obtain ⟨D, hD, hs⟩ := sig_iff.1 h
  let dc : ℕ → List ℕ × ℕ := fun a => (Encodable.decode (α := List ℕ × ℕ) a).getD default
  have hdc : Computable dc := Primrec.option_getD.to_comp.comp Computable.decode
    (Computable.const default)
  -- the claim (τ, w) is wrong
  let Q : γ × ℕ → Prop := fun p => (!D p.1 (dc p.2).1) = true ∨
    ∃ i, ∃ t, decide (i < (dc p.2).1.length) = true ∧
      ((decide ((dc p.2).1.getD i 0 = 0) = true ∧ jumpB i (prefN X t) = true) ∨
       (decide ((dc p.2).1.getD i 0 ≠ 0) = true ∧ (decide ((dc p.2).1.getD i 0 ≠ 1) = true ∨
         jumpB i (prefN X (dc p.2).2) = false)))
  have hτ : Computable fun q : ((γ × ℕ) × ℕ) × ℕ => (dc q.1.1.2).1 :=
    Computable.fst.comp (hdc.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have hi : Computable fun q : ((γ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hv : Computable fun q : ((γ × ℕ) × ℕ) × ℕ => (dc q.1.1.2).1.getD q.1.2 0 :=
    (Primrec.list_getD 0).to_comp.comp hτ hi
  have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
  have hjb : ∀ (v : Bool) {k : ((γ × ℕ) × ℕ) × ℕ → ℕ}, Computable k →
      Sig X fun q : ((γ × ℕ) × ℕ) × ℕ => jumpB q.1.2 (prefN X (k q)) = v := fun v k hk =>
    ⟨fun q h => decide (jumpB q.1.2 (prefN h (k q)) = v) = true,
      Normal.Op.atom (E := fun (q : ((γ × ℕ) × ℕ) × ℕ) σ => decide (jumpB q.1.2 σ = v))
        (computable_decEq (primrec_jumpB.to_comp.comp (hi.comp Computable.fst) Computable.snd)
          (Computable.const v)) hk, fun q => by simp⟩
  have hQ : Sig X Q := by
    refine (Sig.dec (hnot.comp (hD.comp Computable.fst
      (Computable.fst.comp (hdc.comp Computable.snd))))).or ?_
    refine Sig.existsNat (P := fun q : (γ × ℕ) × ℕ => ∃ t,
      decide (q.2 < (dc q.1.2).1.length) = true ∧
      ((decide ((dc q.1.2).1.getD q.2 0 = 0) = true ∧ jumpB q.2 (prefN X t) = true) ∨
       (decide ((dc q.1.2).1.getD q.2 0 ≠ 0) = true ∧ (decide ((dc q.1.2).1.getD q.2 0 ≠ 1) = true ∨
         jumpB q.2 (prefN X (dc q.1.2).2) = false)))) ?_
    refine Sig.existsNat (P := fun q : ((γ × ℕ) × ℕ) × ℕ =>
      decide (q.1.2 < (dc q.1.1.2).1.length) = true ∧
      ((decide ((dc q.1.1.2).1.getD q.1.2 0 = 0) = true ∧ jumpB q.1.2 (prefN X q.2) = true) ∨
       (decide ((dc q.1.1.2).1.getD q.1.2 0 ≠ 0) = true ∧
        (decide ((dc q.1.1.2).1.getD q.1.2 0 ≠ 1) = true ∨
         jumpB q.1.2 (prefN X (dc q.1.1.2).2) = false)))) ?_
    have hne : ∀ k : ℕ, Computable fun q : ((γ × ℕ) × ℕ) × ℕ =>
        decide ((dc q.1.1.2).1.getD q.1.2 0 ≠ k) := fun k =>
      (hnot.comp (computable_decEq hv (Computable.const k))).of_eq fun q => by simp
    exact (Sig.dec (Primrec.nat_lt.decide.to_comp.comp hi (Computable.list_length.comp hτ))).and
      (((Sig.dec (computable_decEq hv (Computable.const 0))).and (hjb true Computable.snd)).or
        ((Sig.dec (hne 0)).and ((Sig.dec (hne 1)).or (hjb false (Computable.snd.comp
          (hdc.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))))))
  refine ⟨Q, hQ, fun c => ?_⟩
  rw [hs]
  have hmono : ∀ i t t', t ≤ t' → jumpB i (prefN X t) = true → jumpB i (prefN X t') = true := by
    intro i t t' htt h
    simp only [jumpB, length_prefN, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h ⊢
    obtain ⟨L, hL, h⟩ := h
    refine ⟨L, by omega, ?_⟩
    rw [take_prefN _ (by omega)] at h ⊢
    exact Code.evaln_mono htt h
  constructor
  · rintro ⟨L, hL⟩
    have hw : ∀ i, ∃ t, i ∈ JumpSet X → jumpB i (prefN X t) = true := fun i => by
      by_cases h : i ∈ JumpSet X
      · obtain ⟨t, ht⟩ := (jumpB_iff X i).1 h; exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose w hw using hw
    refine ⟨Encodable.encode (prefN (Jf X) L, (Finset.range L).sup w), ?_⟩
    have hd : dc (Encodable.encode (prefN (Jf X) L, (Finset.range L).sup w)) =
        (prefN (Jf X) L, (Finset.range L).sup w) := by simp [dc]
    simp only [Q, hd, hL, Bool.not_true, Bool.false_eq_true, false_or, not_exists, not_and,
      decide_eq_true_eq, length_prefN]
    intro i t hiL
    rw [Normal.getD_prefN (Jf X) hiL]
    by_cases h : i ∈ JumpSet X
    · have h1 : Jf X i = 1 := by simp [Jf, h]
      have h2 := hmono i _ _ (Finset.le_sup (f := w) (Finset.mem_range.2 hiL)) (hw i h)
      simp [h1, h2]
    · have h1 : Jf X i = 0 := by simp [Jf, h]
      have h2 : jumpB i (prefN X t) = false := by
        rw [← Bool.not_eq_true]; exact fun h' => h ((jumpB_iff X i).2 ⟨t, h'⟩)
      simp [h1, h2]
  · rintro ⟨a, ha⟩
    simp only [Q, not_or, not_exists, not_and, decide_eq_true_eq, Bool.not_eq_true',
      Bool.not_eq_false] at ha
    obtain ⟨h1, h2⟩ := ha
    have he : (dc a).1 = prefN (Jf X) (dc a).1.length := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hg : (dc a).1.getD i 0 = (dc a).1[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [getElem_prefN, ← hg]
      by_cases h0 : (dc a).1.getD i 0 = 0
      · have : i ∉ JumpSet X := fun hj => by
          obtain ⟨t, ht⟩ := (jumpB_iff X i).1 hj
          exact (h2 i t hi).1 h0 ht
        rw [h0]; simp [Jf, this]
      · obtain ⟨h3, h4⟩ := (h2 i 0 hi).2 h0
        have h5 : (dc a).1.getD i 0 = 1 := not_not.1 h3
        have : i ∈ JumpSet X := (jumpB_iff X i).2 ⟨_, h4⟩
        rw [h5]; simp [Jf, this]
    exact ⟨(dc a).1.length, by rw [← he]; exact h1⟩

#print axioms Describability.HighOracle.Sig.sig2

end Sig2

/-! ## Highness and Π⁰₂ properties -/

/-- x is high exactly if every Π⁰₂ property of numbers is Σ⁰₂ in x. Label: known (standard). -/
theorem high_iff (x : ℕ → ℕ) : High x ↔ ∀ R : ℕ → ℕ → ℕ → Bool,
    (Computable fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) →
      Sig2 x fun n => ∀ k, ∃ b, R n k b = true := by
  constructor
  · intro hx R hR
    -- the complement is Σ⁰₁ in ∅′, hence reducible to ∅″
    have h1 : Sig2 (fun _ => 0) fun n : ℕ => ∃ k, ¬ ∃ b, R n k b = true :=
      ⟨fun p => ∃ b, R p.1 p.2 b = true, Sig.existsNat (P := fun q : (ℕ × ℕ) × ℕ =>
        R q.1.1 q.1.2 q.2 = true) (Sig.dec (hR.comp (Computable.pair
          (Computable.fst.comp Computable.fst) (Computable.pair
            (Computable.snd.comp Computable.fst) Computable.snd)))), fun _ => Iff.rfl⟩
    obtain ⟨g, hg, hgs⟩ := Sig.toJump h1.sigJump
    have h2 : Sig (Jf x) fun n : ℕ => Jf (Jf fun _ => 0) (g n) = 0 :=
      ((recFn_iff_recIn _ _).2 hx).sigEq hg (Computable.const 0)
    refine (Sig.sig2 h2).of_iff fun n => ?_
    have h3 := hgs n
    rw [Jf]
    split_ifs with h
    · simp only [iff_false, not_forall]
      exact h3.2 h
    · simp only [iff_true]
      by_contra hc
      push Not at hc
      exact h (h3.1 (by obtain ⟨k, hk⟩ := hc; exact ⟨k, by simpa using hk⟩))
  · intro h
    -- membership in ∅″ is Σ⁰₂, non-membership is Π⁰₂
    obtain ⟨Q, hQ, hs⟩ := Sig.sig2 (sig_jump (Jf fun _ => 0))
    replace hs : ∀ i, i ∈ JumpSet (Jf fun _ => 0) ↔ ∃ a, ¬ Q (i, a) := hs
    obtain ⟨D, hD, hDs⟩ := sig_iff.1 hQ
    have hzero : Computable fun L : ℕ => prefN (fun _ : ℕ => 0) L :=
      computable_prefN (Computable.const 0)
    have hR : Computable fun p : ℕ × ℕ × ℕ => D (p.1, p.2.1) (prefN (fun _ => 0) p.2.2) :=
      hD.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
        (hzero.comp (Computable.snd.comp Computable.snd))
    have h0 : Sig2 x fun i : ℕ => i ∉ JumpSet (Jf fun _ => 0) := by
      refine (h (fun n k b => D (n, k) (prefN (fun _ => 0) b)) hR).of_iff fun i => ?_
      rw [hs, not_exists]
      exact forall_congr' fun k => by rw [not_not, hDs]
    have h1 : Sig2 x fun i : ℕ => i ∈ JumpSet (Jf fun _ => 0) := by
      refine ⟨fun p => ∃ L, D p (prefN (fun _ => 0) L) = true, Sig.existsNat
        (P := fun q : (ℕ × ℕ) × ℕ => D q.1 (prefN (fun _ => 0) q.2) = true)
        (Sig.dec (hD.comp Computable.fst (hzero.comp Computable.snd))), fun i => ?_⟩
      refine (hs i).trans (exists_congr fun k => ?_)
      rw [hDs]
    refine (recFn_iff_recIn _ _).1 (recFn_iff_sig.2 (Sig2.sigJump ?_))
    refine (((h0.comp (f := fun p : ℕ × ℕ => p.1) Computable.fst).and_dec
        (computable_decEq Computable.snd (Computable.const 0))).or
      ((h1.comp (f := fun p : ℕ × ℕ => p.1) Computable.fst).and_dec
        (computable_decEq Computable.snd (Computable.const 1)))).of_iff fun p => ?_
    simp only [decide_eq_true_eq]
    rw [Jf]
    split_ifs with h
    · simp [h, eq_comm]
    · simp [h, eq_comm]

#print axioms Describability.HighOracle.high_iff

/-! ## Sufficiency -/

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- A hypothesis of the form "∃i ∀m R(i, y↾m, x↾m)" is verifiable in the limit by an x-judge. -/
theorem effLimitRel_of_sigma {x : ℕ → ℕ} {R : ℕ → List Bool → List ℕ → Bool}
    (hR : Computable fun p : ℕ × List Bool × List ℕ => R p.1 p.2.1 p.2.2) {H : Set Cantor}
    (hH : ∀ y, y ∈ H ↔ ∃ i, ∀ m, R i (pref y m) (prefN x m) = true) :
    EffLimitVerifiableRel x H := by
  let R' : ℕ → List (Bool × ℕ) → Bool := fun i l => R i (l.map Prod.fst) (l.map Prod.snd)
  have hR' : Computable fun p : Unit × ℕ × List (Bool × ℕ) => R' p.2.1 p.2.2 := by
    have hl : Primrec fun p : Unit × ℕ × List (Bool × ℕ) => p.2.2 :=
      Primrec.snd.comp Primrec.snd
    exact hR.comp (Computable.pair (Computable.fst.comp Computable.snd) (Computable.pair
      (Primrec.list_map hl (Primrec.fst.comp Primrec.snd).to₂).to_comp
      (Primrec.list_map hl (Primrec.snd.comp Primrec.snd).to₂).to_comp))
  have hS : Computable (sigmaM R') := (computable_sigmaM (β := Unit) (R := fun _ => R') hR').comp
    (Computable.const ()) Computable.id
  let zp : List Bool → List ℕ → List (Bool × ℕ) := fun l σ =>
    (List.range l.length).map fun i => (l.getD i false, σ.getD i 0)
  have hzp : Primrec₂ zp := by
    have e1 : Primrec fun q : (List Bool × List ℕ) × ℕ => q.1.1.getD q.2 false :=
      (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have e2 : Primrec fun q : (List Bool × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have e3 : Primrec₂ fun (p : List Bool × List ℕ) (i : ℕ) => (p.1.getD i false, p.2.getD i 0) :=
      Primrec.pair e1 e2
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) e3
  have hzip : ∀ (y : Cantor) t, zp (prefN y t) (prefN x t) = prefN (fun n => (y n, x n)) t := by
    intro y t
    refine List.ext_getElem (by simp [zp]) fun i h1 h2 => ?_
    have hi : i < t := by simpa using h2
    simp only [zp, List.getElem_map, List.getElem_range, getElem_prefN]
    rw [Normal.getD_prefN x hi, List.getD_eq_getElem _ _ (by simpa using hi), getElem_prefN]
  refine ⟨fun l => sigmaM R' (zp l (prefN x l.length)), ?_, fun y => ?_⟩
  · rw [recFn_iff_sig]
    exact ⟨fun p h => decide (sigmaM R' (zp p.1 (prefN h p.1.length)) = p.2) = true,
      Normal.Op.atom (E := fun (p : List Bool × Bool) σ => decide (sigmaM R' (zp p.1 σ) = p.2))
        (computable_decEq (hS.comp (hzp.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp)
          (Computable.snd.comp Computable.fst))
        (Computable.list_length.comp Computable.fst), fun p => by simp⟩
  · have h1 : ∀ t, sigmaM R' (zp (prefN y t) (prefN x (prefN y t).length)) =
        sigmaM R' (prefN (fun n => (y n, x n)) t) := fun t => by
      rw [length_prefN, hzip y t]
    simp only [h1]
    rw [hH, sigmaM_spec]
    refine exists_congr fun i => forall_congr' fun m => ?_
    have h2 : (prefN (fun n => (y n, x n)) m).map Prod.fst = pref y m := by
      simp [prefN, pref, List.map_ofFn, Function.comp_def]
    have h3 : (prefN (fun n => (y n, x n)) m).map Prod.snd = prefN x m := by
      simp [prefN, List.map_ofFn, Function.comp_def]
    simp only [R', h2, h3]

#print axioms Describability.HighOracle.effLimitRel_of_sigma

/-- The program e has not been seen to contradict the answers l. -/
def noConf (e : ℕ) (l : List Bool) : Bool := (List.range l.length).all fun n =>
  ((Code.evaln l.length (Denumerable.ofNat Code e) n).map fun v =>
    decide (v = Encodable.encode (l.getD n false))).getD true

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem primrec_noConf : Primrec₂ noConf := by
  refine Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
  have hl : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  refine Primrec.option_getD.comp (Primrec.option_map (Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair (Primrec.list_length.comp hl) ((Primrec.ofNat Code).comp
      (Primrec.fst.comp Primrec.fst))) Primrec.snd)) ?_) (Primrec.const true)
  exact Primrec.eq.decide.comp Primrec.snd (Primrec.encode.comp ((Primrec.list_getD false).comp
    (hl.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))

#print axioms Describability.HighOracle.primrec_noConf

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- If the program e is total, it computes ω exactly if no contradiction is ever seen. -/
theorem noConf_forever {e : ℕ} (he : ∀ n, ∃ s, (Code.evaln s (Denumerable.ofNat Code e) n).isSome)
    (ω : Cantor) : (∀ m, noConf e (pref ω m) = true) ↔
      ∀ n, Encodable.encode (ω n) ∈ (Denumerable.ofNat Code e).eval n := by
  constructor
  · intro h n
    obtain ⟨s, hs⟩ := he n
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    have h1 := h (max s (n + 1))
    simp only [noConf, List.all_eq_true, List.mem_range, length_pref] at h1
    have h2 := h1 n (by omega)
    have hv' : Code.evaln (max s (n + 1)) (Denumerable.ofNat Code e) n = some v :=
      Code.evaln_mono (le_max_left _ _) hv
    rw [hv', getD_pref ω (by omega)] at h2
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at h2
    rw [← h2]
    exact Code.evaln_sound hv
  · intro h m
    simp only [noConf, List.all_eq_true, List.mem_range, length_pref]
    intro n hn
    rw [getD_pref ω hn]
    cases hv : Code.evaln m (Denumerable.ofNat Code e) n with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
      exact Part.mem_unique (Code.evaln_sound hv) (h n)

#print axioms Describability.HighOracle.noConf_forever

/-- A judge with a high oracle verifies in the limit that the respondent is a machine. -/
theorem K_of_high {x : ℕ → ℕ} (hx : High x) : EffLimitVerifiableRel x K := by
  have hT := (high_iff x).1 hx
    (fun e n s => (Code.evaln s (Denumerable.ofNat Code e) n).isSome) (by
      exact (Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair
        (Primrec.snd.comp Primrec.snd) ((Primrec.ofNat Code).comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))).to_comp)
  obtain ⟨Q, hQ, hs⟩ := hT
  obtain ⟨D, hD, hDs⟩ := sig_iff.1 hQ
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
  refine effLimitRel_of_sigma (R := fun i l σ => !D i.unpair σ && noConf i.unpair.1 l) ?_ fun ω => ?_
  · have hi : Computable fun p : ℕ × List Bool × List ℕ => p.1.unpair :=
      Computable.unpair.comp Computable.fst
    exact hand.comp (hnot.comp (hD.comp hi (Computable.snd.comp Computable.snd)))
      (primrec_noConf.to_comp.comp (Computable.fst.comp hi) (Computable.fst.comp Computable.snd))
  · show Computable ω ↔ _
    rw [computable_iff_code]
    simp only [Bool.and_eq_true, forall_and, Bool.not_eq_true']
    have hD0 : ∀ p, (∀ m, D p (prefN x m) = false) ↔ ¬ Q p := fun p => by
      rw [hDs, not_exists]; simp only [Bool.not_eq_true]
    simp only [hD0]
    constructor
    · rintro ⟨c, hc⟩
      have htot : ∀ n, ∃ s, (Code.evaln s (Denumerable.ofNat Code (Encodable.encode c)) n).isSome := by
        intro n
        obtain ⟨s, hs⟩ := Code.evaln_complete.1 (hc n)
        exact ⟨s, by rw [Denumerable.ofNat_encode, Option.mem_def.1 hs]; rfl⟩
      obtain ⟨a, ha⟩ := (hs _).1 htot
      refine ⟨Nat.pair (Encodable.encode c) a, by simpa using ha, ?_⟩
      rw [Nat.unpair_pair]
      exact (noConf_forever htot ω).2 (by simpa using hc)
    · rintro ⟨i, h1, h2⟩
      have htot := (hs i.unpair.1).2 ⟨i.unpair.2, h1⟩
      exact ⟨_, (noConf_forever htot ω).1 h2⟩

#print axioms Describability.HighOracle.K_of_high

/-! ## Necessity -/

/-- The first m entries of the k-th column that are visible on the word u. -/
def colW (u : List Bool) (k m : ℕ) : List Bool :=
  (List.range m).map fun j => u.getD (Nat.pair k j) false

/-- The word u violates a restriction of the class T(n): some column k leaves the class of B before
any b with R(n,k,b) has turned up. -/
def badT (B : List Bool → Bool) (R : ℕ → ℕ → ℕ → Bool) (n : ℕ) (u : List Bool) : Bool :=
  (List.range (u.length + 1)).any fun k => (List.range (u.length + 1)).any fun m =>
    ((List.range m).all fun j => decide (Nat.pair k j < u.length)) &&
      (((List.range (m + 1)).all fun b => !R n k b) && !B (colW u k m))

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
theorem computable_badT {B : List Bool → Bool} (hB : Computable B) {R : ℕ → ℕ → ℕ → Bool}
    (hR : Computable fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) : Computable₂ (badT B R) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
  let T := ((ℕ × List Bool) × ℕ) × ℕ
  have hu : Primrec fun p : T => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec fun p : T => p.1.2 := Primrec.snd.comp Primrec.fst
  have hm : Primrec fun p : T => p.2 := Primrec.snd
  have hn : Primrec fun p : T => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have c1 : Computable fun p : T => (List.range p.2).all fun j =>
      decide (Nat.pair p.1.2 j < p.1.1.2.length) :=
    (Primrec.list_all (Primrec.list_range.comp hm) (Primrec.nat_lt.decide.comp
      (Primrec₂.natPair.comp (hk.comp Primrec.fst) Primrec.snd)
      (Primrec.list_length.comp (hu.comp Primrec.fst))).to₂).to_comp
  have c2 : Computable fun p : T => (List.range (p.2 + 1)).all fun b => !R p.1.1.1 p.1.2 b := by
    refine computable_list_all (f := fun p : T => List.range (p.2 + 1))
      (p := fun p b => !R p.1.1.1 p.1.2 b)
      (Primrec.list_range.comp (Primrec.succ.comp hm)).to_comp ?_
    have e1 : Computable fun q : T × ℕ => (q.1.1.1.1, q.1.1.2, q.2) :=
      Computable.pair (hn.to_comp.comp Computable.fst)
        (Computable.pair (hk.to_comp.comp Computable.fst) Computable.snd)
    have e2 : Computable fun q : T × ℕ => R q.1.1.1.1 q.1.1.2 q.2 := by
      have e3 := Computable.comp hR e1
      exact e3
    have e4 := hnot.comp e2
    exact e4
  have c3 : Computable fun p : T => !B (colW p.1.1.2 p.1.2 p.2) := by
    have e1 : Primrec₂ fun (p : T) (j : ℕ) => p.1.1.2.getD (Nat.pair p.1.2 j) false :=
      ((Primrec.list_getD false).comp (hu.comp Primrec.fst)
        (Primrec₂.natPair.comp (hk.comp Primrec.fst) Primrec.snd)).to₂
    have e2 : Computable fun p : T => colW p.1.1.2 p.1.2 p.2 :=
      (Primrec.list_map (Primrec.list_range.comp hm) e1).to_comp
    exact hnot.comp (hB.comp e2)
  have hr : Primrec fun p : (ℕ × List Bool) × ℕ => List.range (p.1.2.length + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.fst)))
  have c4 : Computable₂ fun (p : ℕ × List Bool) (k : ℕ) => (List.range (p.2.length + 1)).any fun m =>
      ((List.range m).all fun j => decide (Nat.pair k j < p.2.length)) &&
        (((List.range (m + 1)).all fun b => !R p.1 k b) && !B (colW p.2 k m)) :=
    (computable_list_any (f := fun p : (ℕ × List Bool) × ℕ => List.range (p.1.2.length + 1))
      hr.to_comp (hand.comp c1 (hand.comp c2 c3)).to₂).to₂
  exact (computable_list_any (f := fun p : ℕ × List Bool => List.range (p.2.length + 1))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      Primrec.snd))).to_comp c4).to₂

#print axioms Describability.HighOracle.computable_badT

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- ω never violates T(n) exactly if each column obeys B as long as it is not freed. -/
theorem badT_never (B : List Bool → Bool) (R : ℕ → ℕ → ℕ → Bool) (n : ℕ) (ω : Cantor) :
    (∀ N, badT B R n (pref ω N) = false) ↔ ∀ k m, (∀ b ≤ m, R n k b = false) →
      B (pref (fun j => ω (Nat.pair k j)) m) = true := by
  have hcol : ∀ k m N, (∀ j < m, Nat.pair k j < N) →
      colW (pref ω N) k m = pref (fun j => ω (Nat.pair k j)) m := by
    intro k m N h
    refine List.ext_getElem (by simp [colW, pref]) fun i h1 h2 => ?_
    have hi : i < m := by simpa [colW] using h1
    simp only [colW, List.getElem_map, List.getElem_range]
    rw [getD_pref ω (h i hi)]
    simp [pref]
  constructor
  · intro h k m hb
    by_contra hB
    have h1 := h ((Finset.range m).sup (fun j => Nat.pair k j) + k + m + 1)
    rw [← Bool.not_eq_true] at h1
    refine h1 ?_
    have hlt : ∀ j < m, Nat.pair k j < (Finset.range m).sup (fun j => Nat.pair k j) + k + m + 1 :=
      fun j hj => by
        have : Nat.pair k j ≤ (Finset.range m).sup (fun j => Nat.pair k j) :=
          Finset.le_sup (f := fun j => Nat.pair k j) (Finset.mem_range.2 hj)
        omega
    simp only [badT, List.any_eq_true, List.mem_range, length_pref, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨k, by omega, m, by omega, hlt, fun b hb' => hb b (by omega), ?_⟩
    rw [hcol k m _ hlt]
    simpa using hB
  · intro h N
    rw [← Bool.not_eq_true]
    simp only [badT, List.any_eq_true, List.mem_range, length_pref, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_exists, not_and]
    intro k _ m _ h1 h2
    rw [hcol k m N h1, h k m fun b hb => h2 b (by omega)]
    simp

#print axioms Describability.HighOracle.badT_never

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- T(n) contains a machine exactly if P(n) holds. -/
theorem exists_computable_iff {B : List Bool → Bool} (hB : Computable B) (hne : (C B).Nonempty)
    (hno : ∀ ω ∈ C B, ¬ Computable ω) {R : ℕ → ℕ → ℕ → Bool}
    (hR : Computable fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) (n : ℕ) :
    (∀ k, ∃ b, R n k b = true) ↔
      ∃ ω : Cantor, Computable ω ∧ ∀ N, badT B R n (pref ω N) = false := by
  simp only [badT_never]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hne
    let P : ℕ → ℕ × List Bool → Bool := fun k c => R n k c.1 && (decide (c.2.length = c.1) &&
      (List.range (c.1 + 1)).all fun m => B (c.2.take m))
    have hP : Computable₂ P := by
      have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
      have hs : Primrec fun p : ℕ × ℕ × List Bool => p.2.1 := Primrec.fst.comp Primrec.snd
      have hτ : Primrec fun p : ℕ × ℕ × List Bool => p.2.2 := Primrec.snd.comp Primrec.snd
      refine hand.comp (hR.comp (Computable.pair (Computable.const n)
        (Computable.pair Computable.fst hs.to_comp))) (hand.comp
          (Primrec.eq.decide.comp (Primrec.list_length.comp hτ) hs).to_comp ?_)
      exact computable_list_all (f := fun p : ℕ × ℕ × List Bool => List.range (p.2.1 + 1))
        (p := fun p m => B (p.2.2.take m))
        (Primrec.list_range.comp (Primrec.succ.comp hs)).to_comp
        (hB.comp (Primrec.list_take.comp Primrec.snd (hτ.comp Primrec.fst)).to_comp)
    obtain ⟨f, hf, hfs⟩ := exists_computable_choice hP fun k => by
      obtain ⟨b, hb⟩ := h k
      refine ⟨(b, pref z b), ?_⟩
      simp only [P, hb, length_pref, decide_true, Bool.true_and, List.all_eq_true, List.mem_range]
      intro m hm
      rw [take_pref z (by omega)]
      exact hz m
    refine ⟨fun p => (f p.unpair.1).2.getD p.unpair.2 false, ?_, fun k m hb => ?_⟩
    · exact (Primrec.list_getD false).to_comp.comp (Computable.snd.comp (hf.comp
        (Computable.fst.comp Computable.unpair))) (Computable.snd.comp Computable.unpair)
    · have h1 := hfs k
      simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
      obtain ⟨h2, h3, h4⟩ := h1
      have hm : m < (f k).1 := by
        by_contra hge
        rw [hb _ (not_lt.1 hge)] at h2; exact Bool.noConfusion h2
      have h5 : pref (fun j => (f (Nat.pair k j).unpair.1).2.getD (Nat.pair k j).unpair.2 false) m =
          (f k).2.take m := by
        refine List.ext_getElem (by simp [pref]; omega) fun i h6 h7 => ?_
        have hi : i < (f k).2.length := by simp [pref] at h6; omega
        simp [pref, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [h5]
      exact h4 m (by omega)
  · rintro ⟨ω, hω, h⟩ k
    by_contra hk
    push Not at hk
    refine hno (fun j => ω (Nat.pair k j)) (fun m => h k m fun b _ => by simpa using hk b) ?_
    exact hω.comp (Primrec₂.natPair.to_comp.comp (Computable.const k) Computable.id)

#print axioms Describability.HighOracle.exists_computable_iff

-- Auxiliary lemma for the high oracles; no separate counterpart in the paper (formalization tool).
/-- Compactness: all segments of some sequence satisfy G exactly if for every N there is a word of
length N all of whose initial segments satisfy G. -/
theorem compact_words (G : List Bool → Prop) :
    (∃ ω : Cantor, ∀ N, G (pref ω N)) ↔
      ∀ N, ∃ u ∈ allLists N, ∀ t ≤ N, G (u.take t) := by
  constructor
  · rintro ⟨ω, h⟩ N
    exact ⟨pref ω N, mem_allLists.2 (length_pref ω N), fun t ht => by
      rw [take_pref ω ht]; exact h t⟩
  · intro h
    let F : ℕ → Set Cantor := fun N => {ω | ∀ t ≤ N, G (pref ω t)}
    have hcl : ∀ N, IsClosed (F N) := fun N => by
      have : F N = ⋂ t, ⋂ _ : t ≤ N, {ω : Cantor | G (pref ω t)} := by ext; simp [F]
      rw [this]
      exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_pref t G
    obtain ⟨ω, hω⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun N ω hω t ht => hω t (by omega)) (fun N => by
        obtain ⟨u, hu, hG⟩ := h N
        have hlen := mem_allLists.1 hu
        refine ⟨fun n => u.getD n false, fun t ht => ?_⟩
        have h1 := pad_mem_cyl u
        rw [cyl, mem_ofPred_eq, hlen] at h1
        rw [← take_pref _ ht, h1]
        exact hG t ht) (hcl 0).isCompact hcl
    exact ⟨ω, fun N => mem_iInter.1 hω N N le_rfl⟩

#print axioms Describability.HighOracle.compact_words

/-- If an x-judge verifies in the limit that the respondent is a machine, then x is high. -/
theorem high_of_K {x : ℕ → ℕ} (h : EffLimitVerifiableRel x K) : High x := by
  obtain ⟨M, hM, hs⟩ := h
  obtain ⟨B, hB, hne, hno⟩ := exists_pi01_no_computable
  rw [high_iff]
  intro R hR
  -- Q(n, s): for some N no word of length N is compatible both with T(n) and with C_s
  let u : ℕ → ℕ → List Bool := fun N i => (allLists N).getD i []
  have hu : Computable₂ u := (Primrec.list_getD []).to_comp.comp
    (computable_allLists.comp Computable.fst) Computable.snd
  let Bad : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ → Prop := fun q =>
    decide (q.2 ≤ q.1.1.2) = true ∧ (badT B R q.1.1.1.1 ((u q.1.1.2 q.1.2).take q.2) = true ∨
      (decide (q.1.1.1.2 ≤ q.2) = true ∧ M ((u q.1.1.2 q.1.2).take q.2) = false))
  let Q : ℕ × ℕ → Prop := fun p => ∃ N, ∀ i < (allLists N).length, ∃ t, Bad (((p, N), i), t)
  have hQ : Sig x Q := by
    have hN : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hw : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (u q.1.1.2 q.1.2).take q.2 :=
      Primrec.list_take.to_comp.comp Computable.snd (hu.comp hN (Computable.snd.comp Computable.fst))
    have hp : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hB' : Sig x Bad :=
      (Sig.dec (Primrec.nat_le.decide.to_comp.comp Computable.snd hN)).and
        ((Sig.dec ((computable_badT hB hR).comp (Computable.fst.comp hp) hw)).or
          ((Sig.dec (Primrec.nat_le.decide.to_comp.comp (Computable.snd.comp hp)
            Computable.snd)).and (hM.sigEq hw (Computable.const false))))
    exact Sig.existsNat (P := fun q : (ℕ × ℕ) × ℕ => ∀ i < (allLists q.2).length,
      ∃ t, Bad ((q, i), t)) (Sig.ball (P := fun q : ((ℕ × ℕ) × ℕ) × ℕ => ∃ t, Bad (q, t))
        hB'.existsNat (n := fun q : (ℕ × ℕ) × ℕ => (allLists q.2).length)
          (Computable.list_length.comp (computable_allLists.comp Computable.snd)))
  refine ⟨Q, hQ, fun n => ?_⟩
  show (∀ k, ∃ b, R n k b = true) ↔ _
  rw [exists_computable_iff hB hne hno hR]
  have h1 : (∃ ω : Cantor, Computable ω ∧ ∀ N, badT B R n (pref ω N) = false) ↔
      ∃ s, ∃ ω : Cantor, ∀ N, badT B R n (pref ω N) = false ∧
        (s ≤ (pref ω N).length → M (pref ω N) = true) := by
    simp only [length_pref]
    constructor
    · rintro ⟨ω, hω, h⟩
      obtain ⟨s, hs'⟩ := (hs ω).1 hω
      exact ⟨s, ω, fun N => ⟨h N, hs' N⟩⟩
    · rintro ⟨s, ω, h⟩
      exact ⟨ω, (hs ω).2 ⟨s, fun t ht => (h t).2 ht⟩, fun N => (h N).1⟩
  rw [h1]
  refine exists_congr fun s => ?_
  rw [compact_words fun w => badT B R n w = false ∧ (s ≤ w.length → M w = true)]
  simp only [Q, not_exists, not_forall]
  refine forall_congr' fun N => ?_
  have hlen : ∀ w ∈ allLists N, ∀ t ≤ N, (w.take t).length = t := fun w hw t ht => by
    rw [List.length_take, mem_allLists.1 hw]; omega
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨i, hi, fun t => ?_⟩
    have hui : u N i = (allLists N)[i] := by
      simp only [u]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [Bad, hui, decide_eq_true_eq, not_and, not_or]
    intro ht
    obtain ⟨h2, h3⟩ := h t ht
    rw [hlen _ hw t ht] at h3
    exact ⟨by simp [h2], fun hst => by simp [h3 hst]⟩
  · rintro ⟨i, hi, h⟩
    have hui : u N i = (allLists N)[i] := by
      simp only [u]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hw : (allLists N)[i] ∈ allLists N := List.getElem_mem hi
    refine ⟨_, hw, fun t ht => ?_⟩
    have h2 := h t
    simp only [Bad, hui, decide_eq_true_eq, not_and, not_or] at h2
    obtain ⟨h3, h4⟩ := h2 ht
    rw [hlen _ hw t ht]
    exact ⟨by simpa using h3, fun hst => by simpa using h4 hst⟩

#print axioms Describability.HighOracle.high_of_K

/-- A judge with the oracle x verifies in the limit "the respondent is a machine" exactly if x is
high (x′ ≥_T ∅″).

Label: we do not know whether it is new; no earlier source was found. Related and known: Jockusch
(1972), see the header of the file. -/
theorem K_effLimitVerifiableRel_iff (x : ℕ → ℕ) : EffLimitVerifiableRel x K ↔ High x :=
  ⟨high_of_K, K_of_high⟩

#print axioms Describability.HighOracle.K_effLimitVerifiableRel_iff

/-- The halting problem ∅′ is high, so a judge who can solve it verifies in the limit that the
respondent is a machine.

Label: consequence of `K_effLimitVerifiableRel_iff`. -/
theorem K_verifiable_from_halting : EffLimitVerifiableRel (Jf fun _ => 0) K :=
  K_of_high (recIn_self _)

#print axioms Describability.HighOracle.K_verifiable_from_halting

/-- No computable oracle is high.

Label: known (elementary); here a consequence of `K_effLimitVerifiableRel_iff`. -/
theorem not_high_of_computable {x : ℕ → ℕ} (hx : Computable x) : ¬ High x := fun h => by
  obtain ⟨M, hM, hs⟩ := (K_effLimitVerifiableRel_iff _).2 h
  exact K_not_effLimitVerifiable ⟨M, RecFn.computable hx hM, hs⟩

#print axioms Describability.HighOracle.not_high_of_computable

end Describability.HighOracle
