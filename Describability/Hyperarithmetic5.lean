import Describability.Hyperarithmetic4

/-!
# The hyperarithmetic hierarchy, part 5: Δ¹₁ ⊆ HYP and the Suslin–Kleene theorem

In the paper: "hyperarithmetic" (Theorem 14(b), Corollary 15; Sacks, 1990). Here the harder
direction: if the graph of f is Δ¹₁, then f ≤_T H(b) for some b ∈ O; together with part 2 this is
the **Suslin–Kleene theorem** (`suslin_kleene`): the formalized definition (`Hyperarithmetic`: the
graph is Δ¹₁) coincides with the one given by the hierarchy (`HYP`).

**Proof.** Let G = the graph of f (Δ¹₁). Since Gᶜ is Σ¹₁, k ∈ G ⇔ (e₀, k) ∉ U, i.e. the tree
T_{(e₀,k)} is well-founded. By the boundedness theorem (part 3) there is a well-founded T_q whose
rank bounds from above the rank of T_{(e₀,k)} for every k ∈ G; hence k ∈ G ⇔ E(∅, ∅) (rank
comparison). The relation E is recursive along the tree T_q (E_iff, Π⁰₂ in terms of the children),
and it is computable from the H-sets by *effective transfinite recursion*: for the index e*
obtained from the recursion theorem, for every node τ ∈ T_q and every shift t ∈ O,
  E(σ, τ) ⇔ ⟨e*, ⟨t, τ, n, σ⟩⟩ ∉ H(N(t, τ))″ = H(2^2^{N(t, τ)})
(`etr_claim`, by induction along the tree; N is the notation of part 4). Thus
G ≤_T H(2^2^{N(1, ∅)}).
-/

namespace Describability.Hyper

open Nat.Partrec (Code)
open Describability.Normal
open Describability.CantorSpace (computable_list_all)

/-! ## The matrices of the recursion -/

/-- The code of the parameters: ⟨t, ⌜τ⌝, n, ⌜σ⌝⟩. -/
def yE (t : ℕ) (τ : List ℕ) (n : ℕ) (σ : List ℕ) : ℕ :=
  Nat.pair t (Nat.pair (Encodable.encode τ) (Nat.pair n (Encodable.encode σ)))

/-- The position in H(N(t, τ)) of the query belonging to the j-th child. -/
def posJ (cS c : Code) (nq e t : ℕ) (τ : List ℕ) (n : ℕ) (σ : List ℕ) (i j : ℕ) : ℕ :=
  Nat.pair (2 ^ 2 ^ Nf cS c (xN nq (sq3 cS c nq t τ j) (τ ++ [j])))
    (Nat.pair e (yE (sq3 cS c nq t τ j) (τ ++ [j]) n (σ ++ [i])))

/-- The computable matrix of the inner condition (Σ⁰₁ in the oracle X = H(N(t, τ))), with the
decoded parameters: σ⌢i ∉ T_{(e₀,n)}, or there is j < |σX| with τ⌢j ∈ T_q and X(posJ) = 0. -/
def DmCore (cS c : Code) (e₀ nq e t : ℕ) (τ : List ℕ) (n : ℕ) (σ : List ℕ) (i : ℕ)
    (σX : List ℕ) : Bool :=
  !uB (e₀, n) (σ ++ [i]) || !((List.range σX.length).all fun j =>
    !(uB nq.unpair (τ ++ [j]) && decide (σX.getD (posJ cS c nq e t τ n σ i j) 1 = 0)))

/-- The inner matrix on the encoded input ⟨y, i⟩. -/
def Dm (cS c : Code) (e₀ nq e y' : ℕ) (σX : List ℕ) : Bool :=
  DmCore cS c e₀ nq e y'.unpair.1.unpair.1 (ofL y'.unpair.1.unpair.2.unpair.1)
    y'.unpair.1.unpair.2.unpair.2.unpair.1 (ofL y'.unpair.1.unpair.2.unpair.2.unpair.2)
    y'.unpair.2 σX

/-- The index of the inner program (depending on e). -/
def eD (cD : Code) (e : ℕ) : ℕ := Encodable.encode (Code.curry cD e)

/-- The outer matrix (Σ⁰₁ in the oracle X′): there is i < |σY| with σY(⟨eD(e), ⟨y, i⟩⟩) = 0. -/
def Dm' (cD : Code) (e y : ℕ) (σY : List ℕ) : Bool :=
  !((List.range σY.length).all fun i =>
    !decide (σY.getD (Nat.pair (eD cD e) (Nat.pair y i)) 1 = 0))

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem getD_prefN_one (X : ℕ → ℕ) (L k : ℕ) :
    (prefN X L).getD k 1 = if k < L then X k else 1 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [prefN]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

#print axioms Describability.Hyper.getD_prefN_one

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dm_yE (cS c : Code) (e₀ nq e t : ℕ) (τ : List ℕ) (n : ℕ) (σ : List ℕ) (i : ℕ)
    (σX : List ℕ) : Dm cS c e₀ nq e (Nat.pair (yE t τ n σ) i) σX =
      DmCore cS c e₀ nq e t τ n σ i σX := by
  simp [Dm, yE, ofL_encode]

#print axioms Describability.Hyper.Dm_yE

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The meaning of the inner matrix for an arbitrary oracle X. -/
theorem DmCore_spec (cS c : Code) (e₀ nq e t : ℕ) (τ : List ℕ) (n : ℕ) (σ : List ℕ) (i : ℕ)
    (X : ℕ → ℕ) :
    (∃ L, DmCore cS c e₀ nq e t τ n σ i (prefN X L) = true) ↔
      (uB (e₀, n) (σ ++ [i]) = true → ∃ j, uB nq.unpair (τ ++ [j]) = true ∧
        X (posJ cS c nq e t τ n σ i j) = 0) := by
  simp only [DmCore, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, List.mem_range,
    length_prefN, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, getD_prefN_one]
  constructor
  · rintro ⟨L, hL | ⟨j, hj, hu, hX⟩⟩ hi
    · rw [hL] at hi; exact absurd hi (by decide)
    · split_ifs at hX with hp
      exact ⟨j, hu, hX⟩
  · intro H
    cases hi : uB (e₀, n) (σ ++ [i])
    · exact ⟨0, Or.inl rfl⟩
    · obtain ⟨j, hu, hX⟩ := H hi
      refine ⟨max (j + 1) (posJ cS c nq e t τ n σ i j + 1), Or.inr ⟨j, by omega, hu, ?_⟩⟩
      split_ifs with hlt
      · exact hX
      · omega

#print axioms Describability.Hyper.DmCore_spec

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The meaning of the outer matrix for an arbitrary oracle Z. -/
theorem Dm'_spec (cD : Code) (e y : ℕ) (Z : ℕ → ℕ) :
    (∃ L, Dm' cD e y (prefN Z L) = true) ↔ ∃ i, Z (Nat.pair (eD cD e) (Nat.pair y i)) = 0 := by
  simp only [Dm', Bool.not_eq_true', List.all_eq_false, List.mem_range, length_prefN,
    Bool.not_eq_false, decide_eq_true_eq, getD_prefN_one]
  constructor
  · rintro ⟨L, i, _, hX⟩
    split_ifs at hX
    exact ⟨i, hX⟩
  · rintro ⟨i, hi⟩
    refine ⟨max (i + 1) (Nat.pair (eD cD e) (Nat.pair y i) + 1), i, by omega, ?_⟩
    split_ifs with hlt
    · exact hi
    · omega

#print axioms Describability.Hyper.Dm'_spec

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_yE : Primrec fun x : ℕ × List ℕ × ℕ × List ℕ => yE x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  Primrec₂.natPair.comp Primrec.fst (Primrec₂.natPair.comp (Primrec.encode.comp
    (Primrec.fst.comp Primrec.snd)) (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp
      Primrec.snd)) (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

#print axioms Describability.Hyper.primrec_yE

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_Dm (cS c : Code) (e₀ nq : ℕ) :
    Primrec fun x : ℕ × ℕ × List ℕ => Dm cS c e₀ nq x.1 x.2.1 x.2.2 := by
  -- the decoded parameters: (e, t, τ, n, σ, i, σX)
  let P := ℕ × ℕ × List ℕ
  have he : Primrec fun x : P => x.1 := Primrec.fst
  have hy : Primrec fun x : P => x.2.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hi : Primrec fun x : P => x.2.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have ht : Primrec fun x : P => x.2.1.unpair.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hy)
  have hy2 : Primrec fun x : P => x.2.1.unpair.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hy)
  have hτ : Primrec fun x : P => ofL x.2.1.unpair.1.unpair.2.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp (Primrec.unpair.comp hy2))
  have hy3 : Primrec fun x : P => x.2.1.unpair.1.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hy2)
  have hn : Primrec fun x : P => x.2.1.unpair.1.unpair.2.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hy3)
  have hσ : Primrec fun x : P => ofL x.2.1.unpair.1.unpair.2.unpair.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hy3))
  have hX : Primrec fun x : P => x.2.2 := Primrec.snd.comp Primrec.snd
  -- posJ on the pairs (x, j)
  have hsq : Primrec fun q : P × ℕ =>
      sq3 cS c nq q.1.2.1.unpair.1.unpair.1 (ofL q.1.2.1.unpair.1.unpair.2.unpair.1) q.2 :=
    (primrec_sq3 cS c).comp (Primrec.pair (Primrec.pair (Primrec.const nq) (Primrec.pair
      (ht.comp Primrec.fst) (hτ.comp Primrec.fst))) Primrec.snd)
  have hτj : Primrec fun q : P × ℕ => ofL q.1.2.1.unpair.1.unpair.2.unpair.1 ++ [q.2] :=
    Primrec.list_append.comp (hτ.comp Primrec.fst) (Primrec.list_cons.comp Primrec.snd
      (Primrec.const []))
  have hσi : Primrec fun q : P × ℕ => ofL q.1.2.1.unpair.1.unpair.2.unpair.2.unpair.2 ++
      [q.1.2.1.unpair.2] :=
    Primrec.list_append.comp (hσ.comp Primrec.fst) (Primrec.list_cons.comp (hi.comp Primrec.fst)
      (Primrec.const []))
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hpos : Primrec fun q : P × ℕ => posJ cS c nq q.1.1 q.1.2.1.unpair.1.unpair.1
      (ofL q.1.2.1.unpair.1.unpair.2.unpair.1) q.1.2.1.unpair.1.unpair.2.unpair.2.unpair.1
      (ofL q.1.2.1.unpair.1.unpair.2.unpair.2.unpair.2) q.1.2.1.unpair.2 q.2 := by
    have hx : Primrec fun q : P × ℕ => xN nq (sq3 cS c nq q.1.2.1.unpair.1.unpair.1
        (ofL q.1.2.1.unpair.1.unpair.2.unpair.1) q.2) (ofL q.1.2.1.unpair.1.unpair.2.unpair.1 ++ [q.2]) :=
      Primrec₂.natPair.comp (Primrec.const nq) (Primrec₂.natPair.comp hsq (Primrec.encode.comp hτj))
    exact Primrec₂.natPair.comp (hpow.comp (Primrec.const 2) (hpow.comp (Primrec.const 2)
      ((primrec_Nf cS).comp (Primrec.const c) hx)))
      (Primrec₂.natPair.comp (he.comp Primrec.fst) (primrec_yE.comp (Primrec.pair hsq
        (Primrec.pair hτj (Primrec.pair (hn.comp Primrec.fst) hσi)))))
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
  have hinner : Primrec₂ fun (x : P) (j : ℕ) =>
      !(uB nq.unpair (ofL x.2.1.unpair.1.unpair.2.unpair.1 ++ [j]) &&
        decide (x.2.2.getD (posJ cS c nq x.1 x.2.1.unpair.1.unpair.1
          (ofL x.2.1.unpair.1.unpair.2.unpair.1) x.2.1.unpair.1.unpair.2.unpair.2.unpair.1
          (ofL x.2.1.unpair.1.unpair.2.unpair.2.unpair.2) x.2.1.unpair.2 j) 1 = 0)) :=
    Primrec.not.comp (hand.comp (primrec_uB.comp (Primrec.const _) hτj)
      (Primrec.eq.decide.comp ((Primrec.list_getD 1).comp (hX.comp Primrec.fst) hpos)
        (Primrec.const 0)))
  have hall := Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hX)) hinner
  have huB : Primrec fun x : P => uB (e₀, x.2.1.unpair.1.unpair.2.unpair.2.unpair.1)
      (ofL x.2.1.unpair.1.unpair.2.unpair.2.unpair.2 ++ [x.2.1.unpair.2]) :=
    primrec_uB.comp (Primrec.pair (Primrec.const e₀) hn) (Primrec.list_append.comp hσ
      (Primrec.list_cons.comp hi (Primrec.const [])))
  exact (hor.comp (Primrec.not.comp huB) (Primrec.not.comp hall)).of_eq fun x => rfl

#print axioms Describability.Hyper.primrec_Dm

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_Dm' (cD : Code) :
    Primrec fun x : ℕ × ℕ × List ℕ => Dm' cD x.1 x.2.1 x.2.2 := by
  have heD : Primrec (eD cD) := Primrec.encode.comp (Code.primrec₂_curry.comp
    (Primrec.const cD) Primrec.id)
  have hinner : Primrec₂ fun (x : ℕ × ℕ × List ℕ) (i : ℕ) =>
      !decide (x.2.2.getD (Nat.pair (eD cD x.1) (Nat.pair x.2.1 i)) 1 = 0) :=
    Primrec.not.comp (Primrec.eq.decide.comp ((Primrec.list_getD 1).comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec₂.natPair.comp
        (heD.comp (Primrec.fst.comp Primrec.fst)) (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))) (Primrec.const 0))
  exact (Primrec.not.comp (Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp
    (Primrec.snd.comp Primrec.snd))) hinner)).of_eq fun x => rfl

#print axioms Describability.Hyper.primrec_Dm'

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- For a computable Bool matrix there is a program that outputs 1/0 on the input ⟨e, ⟨y, ⌜σ⌝⟩⟩. -/
theorem exists_code_matrix {M : ℕ → ℕ → List ℕ → Bool}
    (hM : Primrec fun x : ℕ × ℕ × List ℕ => M x.1 x.2.1 x.2.2) :
    ∃ cM : Code, ∀ e y σ, (Code.curry cM e).eval (Nat.pair y (Encodable.encode σ)) =
      Part.some (M e y σ).toNat := by
  let F : ℕ → ℕ := fun x => (M x.unpair.1 x.unpair.2.unpair.1 (ofL x.unpair.2.unpair.2)).toNat
  have hF : Computable F :=
    ((Primrec.dom_bool Bool.toNat).comp (hM.comp (Primrec.pair (Primrec.fst.comp Primrec.unpair)
      (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp
          (Primrec.snd.comp Primrec.unpair)))))))).to_comp
  obtain ⟨cM, hcM⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  refine ⟨cM, fun e y σ => ?_⟩
  rw [Code.eval_curry, hcM]
  simp [F, ofL_encode]

#print axioms Describability.Hyper.exists_code_matrix

/-! ## Effective transfinite recursion -/

section ETR

variable {cS c : Code}
  (hcS : ∀ y, cS.eval y = Sq3 y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2)
  (hc : ∀ x, c.eval x = Part.some (Nf cS c x))
  {e₀ nq : ℕ} {cD cD' cs : Code}
  (hcD : ∀ e y σ, (Code.curry cD e).eval (Nat.pair y (Encodable.encode σ)) =
    Part.some (Dm cS c e₀ nq e y σ).toNat)
  (hcD' : ∀ e y σ, (Code.curry cD' e).eval (Nat.pair y (Encodable.encode σ)) =
    Part.some (Dm' cD e y σ).toNat)
  (hfix : (Code.curry cD' (Encodable.encode cs)).eval = cs.eval)
include hcS hc hcD hcD' hfix

/-- The core of the proof of the Suslin–Kleene theorem (effective transfinite recursion; no
separate counterpart in the paper): for every well-founded node τ ∈ T_q and every t ∈ O
E(σ, τ) ⇔ ⟨e*, ⟨t, τ, n, σ⟩⟩ ∉ H(2^2^{N(t, τ)}). -/
theorem etr_claim (τ : List ℕ) (hτ : Acc (ch nq.unpair) τ) :
    ∀ t, OK none t → ∀ n σ, E (e₀, n) nq.unpair σ τ ↔
      Hs (2 ^ 2 ^ Nf cS c (xN nq t τ)) (Nat.pair (Encodable.encode cs) (yE t τ n σ)) = 0 := by
  induction hτ with
  | intro τ hacc ih =>
    intro t ht n σ
    have hτ : Acc (ch nq.unpair) τ := Acc.intro τ hacc
    obtain ⟨hseq, hN, _⟩ := N3_mem_O hcS hc nq τ hτ t ht
    rw [Hs_two_two hN]
    set X := Hs (Nf cS c (xN nq t τ)) with hXdef
    -- outer level
    have r1 : Jf (Jf X) (Nat.pair (Encodable.encode cs) (yE t τ n σ)) = 0 ↔
        Nat.pair (Encodable.encode cs) (yE t τ n σ) ∉ JumpSet (Jf X) := by
      simp only [Jf]; split_ifs with h <;> simp [h]
    have r2 : Nat.pair (Encodable.encode cs) (yE t τ n σ) ∈ JumpSet (Jf X) ↔
        ∃ L, Dm' cD (Encodable.encode cs) (yE t τ n σ) (prefN (Jf X) L) = true := by
      rw [← mem_jumpSet_congr hfix]
      exact mem_jumpSet_iff (hcD' (Encodable.encode cs)) _ _
    have r4 : ∀ i, Jf X (Nat.pair (eD cD (Encodable.encode cs)) (Nat.pair (yE t τ n σ) i)) = 0 ↔
        ¬ (uB (e₀, n) (σ ++ [i]) = true → ∃ j, uB nq.unpair (τ ++ [j]) = true ∧
          X (posJ cS c nq (Encodable.encode cs) t τ n σ i j) = 0) := by
      intro i
      rw [← DmCore_spec]
      simp only [← Dm_yE]
      rw [← mem_jumpSet_iff (hcD (Encodable.encode cs)) X (Nat.pair _ i)]
      simp only [Jf, eD]
      split_ifs with h <;> simp [h]
    -- the children
    have r6 : ∀ i j, uB nq.unpair (τ ++ [j]) = true →
        (X (posJ cS c nq (Encodable.encode cs) t τ n σ i j) = 0 ↔
          E (e₀, n) nq.unpair (σ ++ [i]) (τ ++ [j])) := by
      intro i j hj
      rw [hXdef, posJ, Hs_N_slice hcS hc nq τ hτ ht j hj]
      exact (ih (τ ++ [j]) ⟨hj, j, rfl⟩ _ (hseq j).1 n (σ ++ [i])).symm
    rw [r1, r2, Dm'_spec, E_iff hτ]
    simp only [r4, not_exists, not_not]
    constructor
    · intro H i hi
      obtain ⟨j, hj, hE⟩ := H i hi
      exact ⟨j, hj, (r6 i j hj).2 hE⟩
    · intro H i hi
      obtain ⟨j, hj, hX⟩ := H i hi
      exact ⟨j, hj, (r6 i j hj).1 hX⟩

#print axioms Describability.Hyper.etr_claim

end ETR

/-! ## The Suslin–Kleene theorem -/

/-- The harder direction of the Suslin–Kleene theorem (in the paper "hyperarithmetic", Sacks 1990):
if the graph of f is Δ¹₁, then f ≤_T H(b) for some b ∈ O. -/
theorem HYP_of_hyperarithmetic {f : ℕ → ℕ} (hf : Hyperarithmetic f) : HYP f := by
  -- 1. the graph as a subset of ℕ
  let G : Set ℕ := {k | f k.unpair.1 = k.unpair.2}
  have hG : Delta11 G := by
    refine ⟨?_, ?_⟩
    · exact sigma11_preimage (fun k : ℕ => k.unpair) Computable.unpair hf.1
    · exact sigma11_preimage (fun k : ℕ => k.unpair) Computable.unpair hf.2
  -- 2. the trees
  obtain ⟨e₀, he₀⟩ := sigma11_universal hG.2
  have hGU : ∀ k, k ∈ G ↔ (e₀, k) ∉ U := fun k => by
    rw [← he₀]; simp
  -- 3. boundedness
  obtain ⟨q, hqU, hbd⟩ := boundedness hG.1 (p := fun k => (e₀, k))
    (Computable.pair (Computable.const e₀) Computable.id) hGU
  have hGE : ∀ k, k ∈ G ↔ E (e₀, k) q [] [] := by
    intro k
    constructor
    · intro hk
      exact ⟨(wf_ch ((hGU k).1 hk)).apply _, hbd k hk⟩
    · intro hE
      exact (hGU k).2 (notU_of_acc hE.1)
  -- 4. the programs
  obtain ⟨cS, hcS⟩ := Code.exists_code.1 (Partrec.nat_iff.1 partrec_Sq3)
  have hcS' : ∀ y, cS.eval y = Sq3 y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2 := by
    intro y; rw [hcS]
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c x => Part.some (Nf cS c x))
    ((primrec_Nf cS).to_comp.partrec₂)
  have hc' : ∀ x, c.eval x = Part.some (Nf cS c x) := fun x => by rw [hc]
  let nq : ℕ := Nat.pair q.1 q.2
  have hnq : nq.unpair = q := by simp [nq]
  obtain ⟨cD, hcD⟩ := exists_code_matrix (primrec_Dm cS c e₀ nq)
  obtain ⟨cD', hcD'⟩ := exists_code_matrix (primrec_Dm' cD)
  obtain ⟨cs, hfix⟩ := Code.fixed_point (f := fun c => Code.curry cD' (Encodable.encode c))
    (Code.primrec₂_curry.comp (Primrec.const cD') Primrec.encode).to_comp
  -- 5. the main claim at the root
  have hroot := etr_claim hcS' hc' hcD hcD' hfix [] (by rw [hnq]; exact (wf_ch hqU).apply _)
    1 OK.one
  obtain ⟨_, hN, _⟩ := N3_mem_O hcS' hc' nq [] (by rw [hnq]; exact (wf_ch hqU).apply _) 1 OK.one
  refine ⟨2 ^ 2 ^ Nf cS c (xN nq 1 []), OK.succ (OK.succ hN), ?_⟩
  -- 6. f ≤_T H(b)
  let b := 2 ^ 2 ^ Nf cS c (xN nq 1 [])
  let pos : ℕ → ℕ := fun k => Nat.pair (Encodable.encode cs) (yE 1 [] k [])
  have hpos : Primrec pos := Primrec₂.natPair.comp (Primrec.const _) (primrec_yE.comp
    (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const []) (Primrec.pair Primrec.id
      (Primrec.const [])))))
  refine ⟨fun n m σ => decide (σ.getD (pos (Nat.pair n m)) 1 = 0), ?_, fun n m => ?_⟩
  · exact (Primrec.eq.decide.comp ((Primrec.list_getD 1).comp (Primrec.snd.comp Primrec.snd)
      (hpos.comp (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd))))
      (Primrec.const 0)).to_comp
  · have h1 : f n = m ↔ Nat.pair n m ∈ G := by simp [G]
    rw [h1, hGE, ← hnq, hroot]
    simp only [decide_eq_true_eq, getD_prefN_one]
    constructor
    · intro h
      exact ⟨pos (Nat.pair n m) + 1, by split_ifs with hlt <;> first | exact h | omega⟩
    · rintro ⟨L, hL⟩
      split_ifs at hL
      exact hL

#print axioms Describability.Hyper.HYP_of_hyperarithmetic

/-- In the paper: "hyperarithmetic" (Theorem 14(b), Corollary 15; Sacks, 1990) —
**Suslin–Kleene theorem**: the definition used in the formalization (the graph of f is Δ¹₁) is
exactly the definition via the hyperarithmetic hierarchy (f ≤_T H(a) for some notation a ∈ O). -/
theorem suslin_kleene (f : ℕ → ℕ) : Hyperarithmetic f ↔ HYP f :=
  ⟨HYP_of_hyperarithmetic, hyperarithmetic_of_HYP⟩

#print axioms Describability.Hyper.suslin_kleene

end Describability.Hyper
