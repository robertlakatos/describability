import Describability.Hyp2

/-!
# The second half of Corollary 15: Kleene's system of notations O

In the paper: Corollary 15: "The same holds for recognizing Kleene's system of notations O, since
O is not hyperarithmetic either (Sacks, 1990)."

**Kleene's O** (the usual definition): 1 ∈ O; if a ∈ O, then 2^a ∈ O and a <_O 2^a; if φₑ is
total, every φₑ(n) ∈ O and φₑ(n) <_O φₑ(n+1), then 3·5^e ∈ O and φₑ(n) <_O 3·5^e; <_O is the
transitive closure of the above edges. Both notions are given by a single inductive predicate
(`OK`): `OK none x` means x ∈ O, `OK (some b) a` means b <_O a.

**Proof (the paper cites it; here a direct reduction).** Using the recursion theorem, for every
n, every node σ of the tree Tₙ and every shift t we give a notation N(t, σ) = 3·5^h, where φ_h is
the following sequence: s₀ = t, s_{k+1} = 2^{N(s_k, σ⌢k)} if σ⌢k ∈ Tₙ, otherwise 2^{s_k}.
* If Tₙ has no infinite branch, then by well-founded induction along the tree N(t, σ) ∈ O for
  every t ∈ O (`N_mem_O`).
* If Tₙ has an infinite branch z, then N(t, z↾j) ∉ O, by induction along the inductive
  definition of O (`N_not_mem_O`).
Hence n ∈ D ⇔ N(1, ∅) ∈ O, so if O were Σ¹₁, D would be too.
Unlike the usual proofs, addition (+_O) is not needed: the shift is provided by the parameter t.
-/

namespace Describability

open Nat.Partrec (Code)

/-! ## Kleene's O -/

/-- Kleene's O and <_O together: `OK none x` ⇔ x ∈ O, `OK (some b) a` ⇔ b <_O a. -/
inductive OK : Option ℕ → ℕ → Prop
  | one : OK none 1
  | succ {a : ℕ} : OK none a → OK none (2 ^ a)
  | succLt {a : ℕ} : OK none a → OK (some a) (2 ^ a)
  | succLtTrans {a b : ℕ} : OK none a → OK (some b) a → OK (some b) (2 ^ a)
  | lim {e : ℕ} (f : ℕ → ℕ) : (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) →
      (∀ n, OK none (f n)) → (∀ n, OK (some (f n)) (f (n + 1))) → OK none (3 * 5 ^ e)
  | limLt {e : ℕ} (f : ℕ → ℕ) (n : ℕ) : (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) →
      (∀ n, OK none (f n)) → (∀ n, OK (some (f n)) (f (n + 1))) →
      OK (some (f n)) (3 * 5 ^ e)
  | limLtTrans {e : ℕ} (f : ℕ → ℕ) (n : ℕ) {b : ℕ} :
      (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) →
      (∀ n, OK none (f n)) → (∀ n, OK (some (f n)) (f (n + 1))) →
      OK (some b) (f n) → OK (some b) (3 * 5 ^ e)

/-- Kleene's system of notations. -/
def KleeneO : Set ℕ := {x | OK none x}

/-! ## Construction of the notations -/

/-- One step of the sequence (x = ⟨n, t, ⌜σ⌝⟩, the next element for the k-th child). The program
with code e will be the fixed point of the recursion theorem, and it is total; therefore we always
call it, and choose afterwards. -/
def hS (e x y i : ℕ) : Part ℕ :=
  ((Denumerable.ofNat Code e).eval (Nat.pair x.unpair.1
      (Nat.pair i (Encodable.encode (ofL x.unpair.2.unpair.2 ++ [y]))))).map fun v =>
    bif uB x.unpair.1.unpair (ofL x.unpair.2.unpair.2 ++ [y]) then 2 ^ v else 2 ^ i

/-- The sequence (in partial recursive form). -/
def Sq (e x k : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some x.unpair.2.unpair.1)
    (fun y IH => IH.bind fun i => hS e x y i) k

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem partrec_Sq : Partrec fun y : ℕ => Sq y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2 := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let A := (ℕ × ℕ) × ℕ
  -- the step function h: p = (a, (y, i))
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
      then 2 ^ v else 2 ^ p.2.2 := by
    have hx : Primrec fun q : (A × (ℕ × ℕ)) × ℕ => q.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hσ : Primrec fun q : (A × (ℕ × ℕ)) × ℕ => ofL q.1.1.1.2.unpair.2.unpair.2 ++ [q.1.2.1] :=
      Primrec.list_append.comp ((Primrec.ofNat (List ℕ)).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hx)))))
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const []))
    have hn : Primrec fun q : (A × (ℕ × ℕ)) × ℕ => q.1.1.1.2.unpair.1.unpair :=
      Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hx))
    exact (Primrec.cond (primrec_uB.comp hn hσ) (hpow.comp (Primrec.const 2) Primrec.snd)
      (hpow.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to_comp
  have hh : Partrec₂ fun (a : A) (q : ℕ × ℕ) => hS a.1.1 a.1.2 q.1 q.2 :=
    (Partrec.map hev hg).of_eq fun p => rfl
  have hrec : Partrec fun a : A => Sq a.1.1 a.1.2 a.2 := by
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

#print axioms Describability.partrec_Sq

/-- The notation: N_c(x) = 3·5^h, where h = curry cS ⟨c, x⟩ is the program of the sequence. -/
def Nf (cS c : Code) (x : ℕ) : ℕ :=
  3 * 5 ^ Encodable.encode (Code.curry cS (Nat.pair (Encodable.encode c) x))

/-- ⟨n, t, ⌜σ⌝⟩ -/
def xN (n t : ℕ) (σ : List ℕ) : ℕ := Nat.pair n (Nat.pair t (Encodable.encode σ))

/-- The total form of the sequence. -/
def sq (cS c : Code) (n t : ℕ) (σ : List ℕ) : ℕ → ℕ
  | 0 => t
  | k + 1 => bif uB n.unpair (σ ++ [k]) then 2 ^ Nf cS c (xN n (sq cS c n t σ k) (σ ++ [k]))
      else 2 ^ sq cS c n t σ k

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem odd_three_mul_pow (e : ℕ) : ¬ 2 ∣ 3 * 5 ^ e := by
  intro h
  have h5 : ¬ 2 ∣ 5 ^ e := by
    intro h'
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h')
    omega
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h3 | h3
  · omega
  · exact h5 h3

#print axioms Describability.odd_three_mul_pow

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem three_mul_pow_ne_two_pow (e a : ℕ) : 3 * 5 ^ e ≠ 2 ^ a := by
  intro h
  cases a with
  | zero => simp at h
  | succ a => exact odd_three_mul_pow e ⟨2 ^ a, by rw [h, pow_succ]; ring⟩

#print axioms Describability.three_mul_pow_ne_two_pow

section Constr

variable {cS c : Code}
  (hcS : ∀ y, cS.eval y = Sq y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2)
  (hc : ∀ x, c.eval x = Part.some (Nf cS c x))
include hcS hc

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
omit hcS in
theorem Sq_eq (n t : ℕ) (σ : List ℕ) (k : ℕ) :
    Sq (Encodable.encode c) (xN n t σ) k = Part.some (sq cS c n t σ k) := by
  induction k with
  | zero => simp [Sq, xN, sq]
  | succ k ih =>
    show (Sq (Encodable.encode c) (xN n t σ) k).bind _ = _
    rw [ih, Part.bind_some]
    simp only [hS, xN, Nat.unpair_pair, ofL, Denumerable.ofNat_encode, hc, Part.map_some, sq]

#print axioms Describability.Sq_eq

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem eval_lim (n t : ℕ) (σ : List ℕ) (k : ℕ) :
    (Denumerable.ofNat Code (Encodable.encode (Code.curry cS
      (Nat.pair (Encodable.encode c) (xN n t σ))))).eval k = Part.some (sq cS c n t σ k) := by
  rw [Denumerable.ofNat_encode, Code.eval_curry, hcS]
  simp only [Nat.unpair_pair]
  exact Sq_eq hc n t σ k

#print axioms Describability.eval_lim

-- Auxiliary lemma for Corollary 15 (O), one direction of the reduction; no separate counterpart in the paper (formalization tool).
/-- If Tₙ has no infinite branch, then for every t ∈ O, N(t, σ) ∈ O and t <_O N(t, σ). -/
theorem N_mem_O (n : ℕ) (hno : ¬ ∃ z : ℕ → ℕ, ∀ k, uB n.unpair (prefN z k) = true) :
    ∀ σ t, OK none t → OK none (Nf cS c (xN n t σ)) ∧ OK (some t) (Nf cS c (xN n t σ)) := by
  -- the child relation is well-founded
  have hwf : WellFounded fun τ σ : List ℕ => uB n.unpair τ = true ∧ ∃ k, τ = σ ++ [k] := by
    by_contra hwf
    rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hwf
    obtain ⟨⟨f, hf⟩⟩ := hwf
    have hdesc : ∀ m, kb (f (m + 1)) (f m) = true := by
      intro m
      obtain ⟨k, hk⟩ := (hf m).2
      rw [hk]
      exact kb_append _ (by simp)
    obtain ⟨z, hz⟩ := path_of_descending f hdesc
    apply hno
    refine ⟨z, fun j => ?_⟩
    obtain ⟨m, hm⟩ := hz j
    have hm' : prefN z j <+: f (m + 1) := by
      obtain ⟨k, hk⟩ := (hf m).2
      rw [hk]
      exact hm.trans (List.prefix_append _ _)
    rw [List.prefix_iff_eq_take.1 hm']
    exact uB_take _ _ _ (hf m).1
  intro σ
  induction σ using hwf.induction with
  | _ σ ih =>
    intro t ht
    have hseq : ∀ k, OK none (sq cS c n t σ k) ∧ OK (some (sq cS c n t σ k)) (sq cS c n t σ (k + 1)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨ht, ?_⟩
        simp only [sq]
        cases hT : uB n.unpair (σ ++ [0])
        · exact OK.succLt ht
        · have := ih (σ ++ [0]) ⟨hT, 0, rfl⟩ t ht
          exact OK.succLtTrans this.1 this.2
      | succ k ihk =>
        have hk1 : OK none (sq cS c n t σ (k + 1)) := by
          simp only [sq]
          cases hT : uB n.unpair (σ ++ [k])
          · exact OK.succ ihk.1
          · exact OK.succ (ih (σ ++ [k]) ⟨hT, k, rfl⟩ _ ihk.1).1
        refine ⟨hk1, ?_⟩
        show OK (some (sq cS c n t σ (k + 1))) (bif uB n.unpair (σ ++ [k + 1]) then
          2 ^ Nf cS c (xN n (sq cS c n t σ (k + 1)) (σ ++ [k + 1])) else 2 ^ sq cS c n t σ (k + 1))
        cases hT : uB n.unpair (σ ++ [k + 1])
        · exact OK.succLt hk1
        · have := ih (σ ++ [k + 1]) ⟨hT, k + 1, rfl⟩ _ hk1
          exact OK.succLtTrans this.1 this.2
    have hmem : ∀ k, sq cS c n t σ k ∈ (Denumerable.ofNat Code (Encodable.encode (Code.curry cS
        (Nat.pair (Encodable.encode c) (xN n t σ))))).eval k := by
      intro k
      rw [eval_lim hcS hc]
      exact Part.mem_some _
    refine ⟨OK.lim (sq cS c n t σ) hmem (fun k => (hseq k).1) (fun k => (hseq k).2), ?_⟩
    exact OK.limLt (sq cS c n t σ) 0 hmem (fun k => (hseq k).1) (fun k => (hseq k).2)

#print axioms Describability.N_mem_O

-- Auxiliary lemma for Corollary 15 (O), the other direction of the reduction; no separate counterpart in the paper (formalization tool).
/-- If z is an infinite branch of Tₙ, then none of N(t, z↾j) and 2^{N(t, z↾j)} is in O. -/
theorem N_not_mem_O (n : ℕ) (z : ℕ → ℕ) (hz : ∀ k, uB n.unpair (prefN z k) = true) :
    ∀ o x, OK o x → o = none → ∀ j t, x ≠ Nf cS c (xN n t (prefN z j)) ∧
      x ≠ 2 ^ Nf cS c (xN n t (prefN z j)) := by
  intro o x h
  induction h with
  | one =>
    intro _ j t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : 1 ≤ 5 ^ Encodable.encode (Code.curry cS (Nat.pair (Encodable.encode c)
          (xN n t (prefN z j)))) := Nat.one_le_pow _ _ (by norm_num)
      simp only [Nf] at h; omega
    · have : 1 ≤ 5 ^ Encodable.encode (Code.curry cS (Nat.pair (Encodable.encode c)
          (xN n t (prefN z j)))) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ 1 ≤ 2 ^ Nf cS c (xN n t (prefN z j)) :=
        Nat.pow_le_pow_right (by norm_num) (by simp only [Nf]; omega)
      omega
  | succ ha iha =>
    intro _ j t
    refine ⟨fun h => three_mul_pow_ne_two_pow _ _ h.symm, fun h => ?_⟩
    have := Nat.pow_right_injective (le_refl 2) h
    exact (iha rfl j t).1 this
  | succLt => intro h; cases h
  | succLtTrans => intro h; cases h
  | @lim e f hf hO hlt ihO ihlt =>
    intro _ j t
    refine ⟨fun h => ?_, fun h => three_mul_pow_ne_two_pow _ _ h⟩
    simp only [Nf] at h
    have he := Nat.pow_right_injective (by norm_num : 2 ≤ 5) (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
    -- f = sq
    have hfs : ∀ k, f k = sq cS c n t (prefN z j) k := by
      intro k
      have := hf k
      rw [show e = Encodable.encode (Code.curry cS (Nat.pair (Encodable.encode c)
        (xN n t (prefN z j)))) from he, eval_lim hcS hc] at this
      exact Part.mem_some_iff.1 this
    have hT : uB n.unpair (prefN z j ++ [z j]) = true := by rw [← prefN_succ]; exact hz (j + 1)
    have hstep : f (z j + 1) = 2 ^ Nf cS c (xN n (sq cS c n t (prefN z j) (z j)) (prefN z (j + 1))) := by
      rw [hfs, prefN_succ]
      simp only [sq, hT, Bool.cond_true]
    exact (ihO (z j + 1) rfl (j + 1) _).2 hstep
  | limLt => intro h; cases h
  | limLtTrans => intro h; cases h

#print axioms Describability.N_not_mem_O

end Constr

-- Auxiliary lemma for Corollary 15: the core of the proof that "O is not hyperarithmetic"; the paper only cites it (Sacks, 1990).
/-- The reduction Uᶜ ≤ O: there is a computable g with n.unpair ∉ U ⇔ g(n) ∈ O. -/
theorem exists_reduction_O_U : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, n.unpair ∉ U ↔ g n ∈ KleeneO := by
  obtain ⟨cS, hcS⟩ := Code.exists_code.1 (Partrec.nat_iff.1 partrec_Sq)
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hNf : Computable₂ fun (c : Code) (x : ℕ) => Nf cS c x :=
    (Primrec.nat_mul.comp (Primrec.const 3) (hpow.comp (Primrec.const 5)
      (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const cS)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd))))).to_comp
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c x => Part.some (Nf cS c x)) hNf.partrec₂
  have hcS' : ∀ y, cS.eval y = Sq y.unpair.1.unpair.1 y.unpair.1.unpair.2 y.unpair.2 := by
    intro y; rw [hcS]
  have hc' : ∀ x, c.eval x = Part.some (Nf cS c x) := fun x => by rw [hc]
  refine ⟨fun n => Nf cS c (xN n 1 []), ?_, fun n => ?_⟩
  · have hx : Primrec fun n : ℕ => xN n 1 [] :=
      Primrec₂.natPair.comp Primrec.id (Primrec.const _)
    exact (hNf.comp (Computable.const c) hx.to_comp :)
  · simp only [U, Set.mem_ofPred_eq, KleeneO]
    constructor
    · intro hno
      exact (N_mem_O hcS' hc' n hno [] 1 OK.one).1
    · intro hO ⟨z, hz⟩
      exact (N_not_mem_O hcS' hc' n z hz none _ hO rfl 0 1).1 rfl

#print axioms Describability.exists_reduction_O_U

-- Auxiliary lemma for Corollary 15: the core of the proof that "O is not hyperarithmetic"; the paper only cites it (Sacks, 1990).
/-- The reduction D ≤ O: there is a computable g with n ∈ D ⇔ g(n) ∈ O. -/
theorem exists_reduction_O : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, n ∈ Dg ↔ g n ∈ KleeneO := by
  obtain ⟨g, hc, h⟩ := exists_reduction_O_U
  refine ⟨fun n => g (Nat.pair n n), hc.comp (Primrec₂.natPair.comp Primrec.id Primrec.id).to_comp,
    fun n => ?_⟩
  rw [← h, Nat.unpair_pair]
  rfl

#print axioms Describability.exists_reduction_O

/-- In the paper: Corollary 15: "O is not hyperarithmetic either". Here a stronger form: O is not
even Σ¹₁. -/
theorem not_sigma11_O : ¬ Sigma11 KleeneO := by
  intro h
  obtain ⟨g, hg, hred⟩ := exists_reduction_O
  apply not_sigma11_Dg
  have := sigma11_preimage g hg h
  convert this using 1
  ext n
  exact hred n

#print axioms Describability.not_sigma11_O

-- In the paper: Corollary 15: "O is not hyperarithmetic either", stated as Δ¹₁.
/-- O is not Δ¹₁ (by Kleene's theorem: it is not hyperarithmetic). -/
theorem not_delta11_O : ¬ Delta11 KleeneO := fun h => not_sigma11_O h.1

#print axioms Describability.not_delta11_O

open Classical in
/-- The ability to recognize O: χ_O. -/
noncomputable def chiO (n : ℕ) : ℕ := if n ∈ KleeneO then 1 else 0

-- In the paper: Corollary 15: the characteristic function of O is not hyperarithmetic.
/-- χ_O is not hyperarithmetic. -/
theorem chiO_not_hyperarithmetic : ¬ Hyperarithmetic chiO := by
  intro h
  apply not_sigma11_O
  have := sigma11_preimage (fun n : ℕ => (n, 1))
    (Computable.pair Computable.id (Computable.const 1)) h.1
  convert this using 1
  ext n
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, chiO]
  split_ifs with hn <;> simp [hn]

#print axioms Describability.chiO_not_hyperarithmetic

/-- In the paper: Corollary 15 (for O): recognizing Kleene's O has, in no certification format,
a Σ¹₁, effectively surely refutable or effectively verifiable-in-the-limit version. -/
theorem cor15_O {α : Type*} [Primcodable α] :
    ¬ ∃ (Φ : List α → ℕ → Option ℕ) (H : Set (ℕ → α)), CertFormat chiO Φ H ∧
      (Sigma11Cl H ∨ EffSurelyRefutableN H ∨ EffLimitVerifiableN H) := by
  rintro ⟨Φ, H, hF, hH | hH⟩
  · exact thm14b chiO_not_hyperarithmetic ⟨Φ, H, hF, hH⟩
  · exact thm14b_special chiO_not_hyperarithmetic ⟨Φ, H, hF, hH⟩

#print axioms Describability.cor15_O

-- Sanity check: 1 ∈ O; no separate counterpart in the paper.
/-- 1 ∈ O. -/
theorem one_mem_O : 1 ∈ KleeneO := OK.one

#print axioms Describability.one_mem_O

/-! ## W and O are Π¹₁-hard -/

/-- A Π¹₁ set: its complement is Σ¹₁. -/
def Pi11 (A : Set ℕ) : Prop := Sigma11 Aᶜ

/-- W is Π¹₁-hard: every Π¹₁ set reduces to W by a computable function. (It follows that W is
not Σ¹₁, since otherwise every Π¹₁ set would be Σ¹₁.) -/
theorem pi11_hard_W {A : Set ℕ} (hA : Pi11 A) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, n ∈ A ↔ g n ∈ W := by
  obtain ⟨e, he⟩ := sigma11_universal hA
  obtain ⟨eN, hc, h⟩ := exists_reduction_W_U
  refine ⟨fun n => eN (Nat.pair e n), hc.comp (Primrec₂.natPair.comp (Primrec.const e)
    Primrec.id).to_comp, fun n => ?_⟩
  rw [← h, Nat.unpair_pair, ← he]
  simp

#print axioms Describability.pi11_hard_W

/-- Kleene's O is Π¹₁-hard: every Π¹₁ set reduces to O by a computable function. -/
theorem pi11_hard_O {A : Set ℕ} (hA : Pi11 A) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, n ∈ A ↔ g n ∈ KleeneO := by
  obtain ⟨e, he⟩ := sigma11_universal hA
  obtain ⟨g, hc, h⟩ := exists_reduction_O_U
  refine ⟨fun n => g (Nat.pair e n), hc.comp (Primrec₂.natPair.comp (Primrec.const e)
    Primrec.id).to_comp, fun n => ?_⟩
  rw [← h, Nat.unpair_pair, ← he]
  simp

#print axioms Describability.pi11_hard_O

end Describability
