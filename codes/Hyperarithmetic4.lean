import Describability.Hyperarithmetic3

/-!
# The hyperarithmetic hierarchy, part 4: notations for the nodes of trees

In the paper: "hyperarithmetic" (Theorem 14(b), Corollary 15). A variant of the construction of
`Hyp3`: by the recursion theorem, to every n (tree Tₙ = T_{n.unpair}), offset t and node σ we
assign a notation N(t, σ) = 3·5^h, where φ_h is the following sequence: s₀ = t,
s_{k+1} = 2^2^2^{N(s_k, σ⌢k)} if σ⌢k ∈ Tₙ, otherwise 2^{s_k}. The triple power is needed so that
u_k = 2^2^{N(s_k, σ⌢k)} <_O N(t, σ): thus among the slices of H(N(t, σ)) there is
H(u_k) = H(N(s_k, σ⌢k))″ (`Hs_N_slice`, `Hs_two_two`), which is used by the effective transfinite
recursion of part 5.
-/

namespace Describability.Hyper

open Nat.Partrec (Code)
open Describability.Normal

/-- The triple power: 2^2^2^v. -/
def tw (v : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ v

/-- One step of the sequence (x = ⟨n, t, ⌜σ⌝⟩). -/
def hS3 (e x y i : ℕ) : Part ℕ :=
  ((Denumerable.ofNat Code e).eval (Nat.pair x.unpair.1
      (Nat.pair i (Encodable.encode (ofL x.unpair.2.unpair.2 ++ [y]))))).map fun v =>
    bif uB x.unpair.1.unpair (ofL x.unpair.2.unpair.2 ++ [y]) then tw v else 2 ^ i

/-- The sequence (in partial recursive form). -/
def Sq3 (e x k : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some x.unpair.2.unpair.1)
    (fun y IH => IH.bind fun i => hS3 e x y i) k

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_tw : Primrec tw := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hpow.comp (Primrec.const 2) (hpow.comp (Primrec.const 2) (hpow.comp (Primrec.const 2)
    Primrec.id))

#print axioms Describability.Hyper.primrec_tw

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem partrec_Sq3 :
    Partrec fun y : ℕ => Sq3 y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2 := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let A := (ℕ × ℕ) × ℕ
  have harg : Computable fun p : A × (ℕ × ℕ) => Nat.pair p.1.1.2.unpair.1
      (Nat.pair p.2.2 (Encodable.encode (ofL p.1.1.2.unpair.2.unpair.2 ++ [p.2.1]))) := by
    have hx : Primrec fun p : A × (ℕ × ℕ) => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hσ : Primrec fun p : A × (ℕ × ℕ) => ofL p.1.1.2.unpair.2.unpair.2 ++ [p.2.1] :=
      Primrec.list_append.comp ((Primrec.ofNat (List ℕ)).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hx)))))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
    exact (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp hx))
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) (Primrec.encode.comp hσ))).to_comp
  have hcode : Computable fun p : A × (ℕ × ℕ) => Denumerable.ofNat Code p.1.1.1 :=
    ((Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hev := Code.eval_part.comp hcode harg
  have hg : Computable₂ fun (p : A × (ℕ × ℕ)) (v : ℕ) =>
      bif uB p.1.1.2.unpair.1.unpair (ofL p.1.1.2.unpair.2.unpair.2 ++ [p.2.1])
      then tw v else 2 ^ p.2.2 := by
    have hx : Primrec fun q : (A × (ℕ × ℕ)) × ℕ => q.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hσ : Primrec fun q : (A × (ℕ × ℕ)) × ℕ => ofL q.1.1.1.2.unpair.2.unpair.2 ++ [q.1.2.1] :=
      Primrec.list_append.comp ((Primrec.ofNat (List ℕ)).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hx)))))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const []))
    have hn : Primrec fun q : (A × (ℕ × ℕ)) × ℕ => q.1.1.1.2.unpair.1.unpair :=
      Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hx))
    exact (Primrec.cond (primrec_uB.comp hn hσ) (primrec_tw.comp Primrec.snd)
      (hpow.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to_comp
  have hh : Partrec₂ fun (a : A) (q : ℕ × ℕ) => hS3 a.1.1 a.1.2 q.1 q.2 :=
    (Partrec.map hev hg).of_eq fun p => rfl
  have hrec : Partrec fun a : A => Sq3 a.1.1 a.1.2 a.2 := by
    have h1 : Computable fun a : A => a.2 := Computable.snd
    have h2 : Partrec fun a : A => (Part.some a.1.2.unpair.2.unpair.1 : Part ℕ) :=
      ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp Primrec.fst))))).to_comp : Computable fun a : A => a.1.2.unpair.2.unpair.1)
    exact (Partrec.nat_rec h1 h2 hh).of_eq fun a => rfl
  have hy : Computable fun y : ℕ => ((y.unpair.1.unpair.1, y.unpair.1.unpair.2), y.unpair.2) :=
    (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
      (Primrec.snd.comp Primrec.unpair)).to_comp
  exact (hrec.comp hy).of_eq fun y => rfl

#print axioms Describability.Hyper.partrec_Sq3

/-- The total form of the sequence. -/
def sq3 (cS c : Code) (n t : ℕ) (σ : List ℕ) : ℕ → ℕ
  | 0 => t
  | k + 1 => bif uB n.unpair (σ ++ [k]) then tw (Nf cS c (xN n (sq3 cS c n t σ k) (σ ++ [k])))
      else 2 ^ sq3 cS c n t σ k

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_Nf (cS : Code) : Primrec₂ fun (c : Code) (x : ℕ) => Nf cS c x := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.const 3) (hpow.comp (Primrec.const 5)
    (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const cS)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd))))

#print axioms Describability.Hyper.primrec_Nf

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_sq3 (cS c : Code) :
    Primrec fun a : (ℕ × ℕ × List ℕ) × ℕ => sq3 cS c a.1.1 a.1.2.1 a.1.2.2 a.2 := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hg : Primrec₂ fun (a : ℕ × ℕ × List ℕ) (p : ℕ × ℕ) =>
      bif uB a.1.unpair (a.2.2 ++ [p.1]) then tw (Nf cS c (xN a.1 p.2 (a.2.2 ++ [p.1])))
      else 2 ^ p.2 := by
    have hσ : Primrec fun q : (ℕ × ℕ × List ℕ) × (ℕ × ℕ) => q.1.2.2 ++ [q.2.1] :=
      Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
    have hx : Primrec fun q : (ℕ × ℕ × List ℕ) × (ℕ × ℕ) => xN q.1.1 q.2.2 (q.1.2.2 ++ [q.2.1]) :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec₂.natPair.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.encode.comp hσ))
    exact Primrec.cond (primrec_uB.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)) hσ)
      (primrec_tw.comp ((primrec_Nf cS).comp (Primrec.const c) hx))
      (hpow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  have h := Primrec.nat_rec (Primrec.fst.comp Primrec.snd) hg
  refine (h.comp Primrec.fst Primrec.snd).of_eq fun a => ?_
  induction a.2 with
  | zero => rfl
  | succ k ih => simp only at ih ⊢; rw [ih]; rfl

#print axioms Describability.Hyper.primrec_sq3

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem two_pow_ltO {a b : ℕ} (ha : OK none a) (h : ltO b a) : ltO b (2 ^ a) :=
  OK.succLtTrans ha h

#print axioms Describability.Hyper.two_pow_ltO

section Constr3

variable {cS c : Code}
  (hcS : ∀ y, cS.eval y = Sq3 y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2)
  (hc : ∀ x, c.eval x = Part.some (Nf cS c x))
include hcS hc

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
omit hcS in
theorem Sq3_eq (n t : ℕ) (σ : List ℕ) (k : ℕ) :
    Sq3 (Encodable.encode c) (xN n t σ) k = Part.some (sq3 cS c n t σ k) := by
  induction k with
  | zero => simp [Sq3, xN, sq3]
  | succ k ih =>
    show (Sq3 (Encodable.encode c) (xN n t σ) k).bind _ = _
    rw [ih, Part.bind_some]
    simp only [hS3, xN, Nat.unpair_pair, ofL, Denumerable.ofNat_encode, hc, Part.map_some, sq3]

#print axioms Describability.Hyper.Sq3_eq

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem eval_lim3 (n t : ℕ) (σ : List ℕ) (k : ℕ) :
    (Denumerable.ofNat Code (Encodable.encode (Code.curry cS
      (Nat.pair (Encodable.encode c) (xN n t σ))))).eval k = Part.some (sq3 cS c n t σ k) := by
  rw [Denumerable.ofNat_encode, Code.eval_curry, hcS]
  simp only [Nat.unpair_pair]
  exact Sq3_eq hc n t σ k

#print axioms Describability.Hyper.eval_lim3

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem mem_lim3 (n t : ℕ) (σ : List ℕ) (k : ℕ) :
    sq3 cS c n t σ k ∈ (Denumerable.ofNat Code (Encodable.encode (Code.curry cS
      (Nat.pair (Encodable.encode c) (xN n t σ))))).eval k := by
  rw [eval_lim3 hcS hc]
  exact Part.mem_some _

#print axioms Describability.Hyper.mem_lim3

/-- For well-founded nodes and t ∈ O: N(t, σ) ∈ O and t <_O N(t, σ); the elements of the sequence
are in O and increasing with respect to <_O. -/
theorem N3_mem_O (n : ℕ) (σ : List ℕ) (hσ : Acc (ch n.unpair) σ) :
    ∀ t, OK none t → (∀ k, OK none (sq3 cS c n t σ k) ∧
      OK (some (sq3 cS c n t σ k)) (sq3 cS c n t σ (k + 1))) ∧
      OK none (Nf cS c (xN n t σ)) ∧ OK (some t) (Nf cS c (xN n t σ)) := by
  induction hσ with
  | intro σ _ ih =>
    intro t ht
    have hstep : ∀ k, OK none (sq3 cS c n t σ k) →
        OK none (sq3 cS c n t σ (k + 1)) ∧
          OK (some (sq3 cS c n t σ k)) (sq3 cS c n t σ (k + 1)) := by
      intro k hk
      show OK none (bif uB n.unpair (σ ++ [k]) then
          tw (Nf cS c (xN n (sq3 cS c n t σ k) (σ ++ [k]))) else 2 ^ sq3 cS c n t σ k) ∧
        OK (some (sq3 cS c n t σ k)) (bif uB n.unpair (σ ++ [k]) then
          tw (Nf cS c (xN n (sq3 cS c n t σ k) (σ ++ [k]))) else 2 ^ sq3 cS c n t σ k)
      cases hT : uB n.unpair (σ ++ [k])
      · exact ⟨OK.succ hk, OK.succLt hk⟩
      · obtain ⟨_, hN, hlt⟩ := ih (σ ++ [k]) ⟨hT, k, rfl⟩ _ hk
        have h1 := OK.succ hN
        have h2 := OK.succ h1
        refine ⟨OK.succ h2, ?_⟩
        exact two_pow_ltO h2 (two_pow_ltO h1 (two_pow_ltO hN hlt))
    have hseq : ∀ k, OK none (sq3 cS c n t σ k) ∧
        OK (some (sq3 cS c n t σ k)) (sq3 cS c n t σ (k + 1)) := by
      intro k
      induction k with
      | zero => exact ⟨ht, (hstep 0 ht).2⟩
      | succ k ihk => exact ⟨(hstep k ihk.1).1, (hstep (k + 1) (hstep k ihk.1).1).2⟩
    refine ⟨hseq, OK.lim (sq3 cS c n t σ) (mem_lim3 hcS hc n t σ) (fun k => (hseq k).1)
      (fun k => (hseq k).2), ?_⟩
    exact OK.limLt (sq3 cS c n t σ) 0 (mem_lim3 hcS hc n t σ) (fun k => (hseq k).1)
      (fun k => (hseq k).2)

#print axioms Describability.Hyper.N3_mem_O

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The child slice: u_j = 2^2^{N(s_j, σ⌢j)} <_O N(t, σ) if σ⌢j ∈ Tₙ. -/
theorem child_ltO (n : ℕ) (σ : List ℕ) (hσ : Acc (ch n.unpair) σ) {t : ℕ} (ht : OK none t)
    (j : ℕ) (hj : uB n.unpair (σ ++ [j]) = true) :
    ltO (2 ^ 2 ^ Nf cS c (xN n (sq3 cS c n t σ j) (σ ++ [j]))) (Nf cS c (xN n t σ)) := by
  obtain ⟨hseq, _, _⟩ := N3_mem_O hcS hc n σ hσ t ht
  have hsj := (hseq j).1
  obtain ⟨_, hN, _⟩ := N3_mem_O hcS hc n (σ ++ [j]) (hσ.inv ⟨hj, j, rfl⟩) _ hsj
  have hu : OK none (2 ^ 2 ^ Nf cS c (xN n (sq3 cS c n t σ j) (σ ++ [j]))) :=
    OK.succ (OK.succ hN)
  have hnext : sq3 cS c n t σ (j + 1) = 2 ^ 2 ^ 2 ^ Nf cS c (xN n (sq3 cS c n t σ j) (σ ++ [j])) := by
    show (bif uB n.unpair (σ ++ [j]) then _ else _) = _
    rw [hj]; rfl
  have h1 : OK (some (2 ^ 2 ^ Nf cS c (xN n (sq3 cS c n t σ j) (σ ++ [j]))))
      (sq3 cS c n t σ (j + 1)) := by
    rw [hnext]; exact OK.succLt hu
  exact OK.limLtTrans (sq3 cS c n t σ) (j + 1) (mem_lim3 hcS hc n t σ)
    (fun k => (hseq k).1) (fun k => (hseq k).2) h1

#print axioms Describability.Hyper.child_ltO

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Hs_N_slice (n : ℕ) (σ : List ℕ) (hσ : Acc (ch n.unpair) σ) {t : ℕ} (ht : OK none t)
    (j : ℕ) (hj : uB n.unpair (σ ++ [j]) = true) (v : ℕ) :
    Hs (Nf cS c (xN n t σ)) (Nat.pair (2 ^ 2 ^ Nf cS c (xN n (sq3 cS c n t σ j) (σ ++ [j]))) v) =
      Hs (2 ^ 2 ^ Nf cS c (xN n (sq3 cS c n t σ j) (σ ++ [j]))) v := by
  have h := child_ltO hcS hc n σ hσ ht j hj
  show Hs (3 * 5 ^ _) _ = _
  rw [Hs_lim]
  simp only [Nat.unpair_pair]
  split_ifs with h'
  · rfl
  · exact absurd (by rw [Nat.unpair_pair]; exact h) h'

#print axioms Describability.Hyper.Hs_N_slice

end Constr3

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Hs_two_two {a : ℕ} (ha : OK none a) : Hs (2 ^ 2 ^ a) = Jf (Jf (Hs a)) := by
  rw [Hs_two_pow (OK.succ ha), Hs_two_pow ha]

#print axioms Describability.Hyper.Hs_two_two

end Describability.Hyper
