import Describability.Tarski

/-!
# Gödel numbering for the language of `Tarski.lean`

A bijective coding of terms and formulas by natural numbers (`Term ≃ ℕ`, `Formula ≃ ℕ`), the
resulting `Primcodable` instance, and the primitive recursiveness of the syntactic operations
(evaluation of closed terms, substitution, closedness, truth value of atomic sentences).

The paper's "computable enumeration σ₀, σ₁, … of the sentences" is here: σₙ = `Formula.dec n`,
if this is a closed formula.
-/

namespace Describability

/-! ## Coding of terms -/

namespace Term

instance : Inhabited Term := ⟨zero⟩

/-- Code of terms: 0 ↦ zero, 4q+1 ↦ succ, 4q+2 ↦ add, 4q+3 ↦ mul, 4q+4 ↦ var. -/
def enc : Term → ℕ
  | zero => 0
  | succ t => 4 * t.enc + 1
  | add a b => 4 * Nat.pair a.enc b.enc + 2
  | mul a b => 4 * Nat.pair a.enc b.enc + 3
  | var i => 4 * i + 4

/-- Decoding. -/
def dec (n : ℕ) : Term :=
  if h : n = 0 then zero
  else
    have hq : (n - 1) / 4 < n := by omega
    have h1 : ((n - 1) / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have h2 : ((n - 1) / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hq
    if (n - 1) % 4 = 0 then succ (dec ((n - 1) / 4))
    else if (n - 1) % 4 = 1 then add (dec ((n - 1) / 4).unpair.1) (dec ((n - 1) / 4).unpair.2)
    else if (n - 1) % 4 = 2 then mul (dec ((n - 1) / 4).unpair.1) (dec ((n - 1) / 4).unpair.2)
    else var ((n - 1) / 4)
termination_by n

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem dec_zero : dec 0 = zero := by rw [dec]; simp

#print axioms Describability.Term.dec_zero

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem dec_succ (n : ℕ) : dec (n + 1) =
    if n % 4 = 0 then succ (dec (n / 4))
    else if n % 4 = 1 then add (dec (n / 4).unpair.1) (dec (n / 4).unpair.2)
    else if n % 4 = 2 then mul (dec (n / 4).unpair.1) (dec (n / 4).unpair.2)
    else var (n / 4) := by
  rw [dec]; simp

#print axioms Describability.Term.dec_succ

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem dec_enc (t : Term) : dec (enc t) = t := by
  induction t with
  | zero => exact dec_zero
  | succ t ih =>
    rw [show enc (succ t) = 4 * enc t + 0 + 1 by simp [enc], dec_succ]
    simp [ih]
  | add a b iha ihb =>
    rw [show enc (add a b) = (4 * Nat.pair (enc a) (enc b) + 1) + 1 by simp only [enc], dec_succ]
    simp [iha, ihb, Nat.mul_add_div]
  | mul a b iha ihb =>
    rw [show enc (mul a b) = (4 * Nat.pair (enc a) (enc b) + 2) + 1 by simp only [enc], dec_succ]
    simp [iha, ihb, Nat.mul_add_div]
  | var i =>
    rw [show enc (var i) = (4 * i + 3) + 1 by simp [enc], dec_succ]
    simp [Nat.mul_add_div]

#print axioms Describability.Term.dec_enc

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem enc_dec (n : ℕ) : enc (dec n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => rw [dec_zero]; rfl
  | succ n =>
    have hq : n / 4 < n + 1 := by omega
    have h1 : (n / 4).unpair.1 < n + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have h2 : (n / 4).unpair.2 < n + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hq
    rw [dec_succ]
    split_ifs with r0 r1 r2
    · simp only [enc, ih _ hq]; omega
    · simp only [enc, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
    · simp only [enc, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
    · simp only [enc]; omega

#print axioms Describability.Term.enc_dec

/-- `Term ≃ ℕ`. -/
def equiv : Term ≃ ℕ := ⟨enc, dec, dec_enc, enc_dec⟩

instance : Primcodable Term := Primcodable.ofEquiv ℕ equiv

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_enc : Primrec enc := Primrec.of_equiv (e := equiv)

#print axioms Describability.Term.primrec_enc

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_dec : Primrec dec := Primrec.of_equiv_symm (e := equiv)

#print axioms Describability.Term.primrec_dec

/-- List of immediate subterms. -/
def children : Term → List Term
  | zero => []
  | succ t => [t]
  | add a b => [a, b]
  | mul a b => [a, b]
  | var _ => []

/-- The codes of the immediate subterms, from the code. -/
def childCodes (n : ℕ) : List ℕ :=
  bif decide (n = 0) then [] else
  bif decide ((n - 1) % 4 = 0) then [(n - 1) / 4] else
  bif decide ((n - 1) % 4 = 3) then [] else
  [((n - 1) / 4).unpair.1, ((n - 1) / 4).unpair.2]

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem children_eq (t : Term) : children t = (childCodes (enc t)).map dec := by
  cases t with
  | zero => rfl
  | succ t => simp [children, childCodes, enc, dec_enc]
  | add a b => simp [children, childCodes, enc, Nat.mul_add_div, dec_enc]
  | mul a b => simp [children, childCodes, enc, Nat.mul_add_div, dec_enc]
  | var i =>
    simp [children, childCodes, enc]

#print axioms Describability.Term.children_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_childCodes : Primrec childCodes := by
  have hq : Primrec fun n : ℕ => (n - 1) / 4 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) (Primrec.const 4)
  have hr : Primrec fun n : ℕ => (n - 1) % 4 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) (Primrec.const 4)
  have hpair : Primrec fun n : ℕ => [((n - 1) / 4).unpair.1, ((n - 1) / 4).unpair.2] :=
    Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.unpair.comp hq)) (Primrec.const []))
  exact Primrec.cond (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)) (Primrec.const [])
    (Primrec.cond (Primrec.eq.decide.comp hr (Primrec.const 0))
      (Primrec.list_cons.comp hq (Primrec.const []))
      (Primrec.cond (Primrec.eq.decide.comp hr (Primrec.const 3)) (Primrec.const []) hpair))

#print axioms Describability.Term.primrec_childCodes

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_children : Primrec children :=
  (Primrec.list_map (primrec_childCodes.comp primrec_enc) (primrec_dec.comp Primrec.snd).to₂).of_eq
    fun t => (children_eq t).symm

#print axioms Describability.Term.primrec_children

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem enc_lt_of_mem_children {t s : Term} (h : s ∈ children t) : enc s < enc t := by
  cases t with
  | zero => simp [children] at h
  | var _ => simp [children] at h
  | succ t => simp [children] at h; subst h; simp [enc]; omega
  | add a b =>
    simp [children] at h
    have := Nat.left_le_pair (enc a) (enc b)
    have := Nat.right_le_pair (enc a) (enc b)
    rcases h with rfl | rfl <;> simp only [enc] <;> omega
  | mul a b =>
    simp [children] at h
    have := Nat.left_le_pair (enc a) (enc b)
    have := Nat.right_le_pair (enc a) (enc b)
    rcases h with rfl | rfl <;> simp only [enc] <;> omega

#print axioms Describability.Term.enc_lt_of_mem_children

/-- A function given by structural recursion is primitive recursive if its step function is. -/
theorem primrec_rec {α σ : Type*} [Primcodable α] [Primcodable σ] (F : α → Term → σ)
    {g : α → Term × List σ → Option σ} (hg : Primrec₂ g)
    (H : ∀ a t, g a (t, (children t).map (F a)) = some (F a t)) : Primrec₂ F :=
  Primrec.nat_omega_rec F (m := fun _ t => enc t) (l := fun _ t => children t)
    (primrec_enc.comp Primrec.snd).to₂ (primrec_children.comp Primrec.snd).to₂ hg
    (fun _ _ _ h => enc_lt_of_mem_children h) H

#print axioms Describability.Term.primrec_rec

/-- The kind of a term: 0 zero, 1 succ, 2 add, 3 mul, 4 var. -/
def tag (t : Term) : ℕ := bif decide (enc t = 0) then 0 else (enc t - 1) % 4 + 1

/-- The index of the term `var i` (irrelevant for other terms). -/
def vidx (t : Term) : ℕ := (enc t - 1) / 4

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_zero : tag zero = 0 := rfl

#print axioms Describability.Term.tag_zero

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_succ (t : Term) : tag (succ t) = 1 := by simp [tag, enc]

#print axioms Describability.Term.tag_succ

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_add (a b : Term) : tag (add a b) = 2 := by simp [tag, enc]

#print axioms Describability.Term.tag_add

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_mul (a b : Term) : tag (mul a b) = 3 := by simp [tag, enc]

#print axioms Describability.Term.tag_mul

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_var (i : ℕ) : tag (var i) = 4 := by simp [tag, enc]

#print axioms Describability.Term.tag_var

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem vidx_var (i : ℕ) : vidx (var i) = i := by simp only [vidx, enc]; omega

#print axioms Describability.Term.vidx_var

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_tag : Primrec tag :=
  Primrec.cond (Primrec.eq.decide.comp primrec_enc (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp primrec_enc
      (Primrec.const 1)) (Primrec.const 4)))

#print axioms Describability.Term.primrec_tag

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_vidx : Primrec vidx :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp primrec_enc (Primrec.const 1)) (Primrec.const 4)

#print axioms Describability.Term.primrec_vidx

/-! ### The constructors are primitive recursive -/

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_succ : Primrec succ :=
  (primrec_dec.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) primrec_enc))).of_eq
    fun t => dec_enc (succ t)

#print axioms Describability.Term.primrec_succ

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_add : Primrec₂ add :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (primrec_enc.comp Primrec.fst) (primrec_enc.comp Primrec.snd)))
    (Primrec.const 2))).of_eq fun p => dec_enc (add p.1 p.2)

#print axioms Describability.Term.primrec_add

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_mul : Primrec₂ mul :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (primrec_enc.comp Primrec.fst) (primrec_enc.comp Primrec.snd)))
    (Primrec.const 3))).of_eq fun p => dec_enc (mul p.1 p.2)

#print axioms Describability.Term.primrec_mul

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_var : Primrec var :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
    (Primrec.const 4))).of_eq fun i => dec_enc (var i)

#print axioms Describability.Term.primrec_var

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem numeral_eq_iterate (m : ℕ) : numeral m = succ^[m] zero := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

#print axioms Describability.Term.numeral_eq_iterate

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_numeral : Primrec numeral :=
  (Primrec.nat_iterate Primrec.id (Primrec.const zero) (primrec_succ.comp Primrec.snd).to₂).of_eq
    fun m => (numeral_eq_iterate m).symm

#print axioms Describability.Term.primrec_numeral

end Term

/-! ### Five-way case split (by constructor) -/

/-- `sel5 n a₀ … a₄` = aₙ (a₄ if n ≥ 4). -/
def sel5 {σ : Type*} (n : ℕ) (a0 a1 a2 a3 a4 : σ) : σ :=
  bif decide (n = 0) then a0 else bif decide (n = 1) then a1 else
  bif decide (n = 2) then a2 else bif decide (n = 3) then a3 else a4

section sel5
variable {σ : Type*} (a0 a1 a2 a3 a4 : σ)
-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem sel5_0 : sel5 0 a0 a1 a2 a3 a4 = a0 := rfl

#print axioms Describability.sel5_0

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem sel5_1 : sel5 1 a0 a1 a2 a3 a4 = a1 := rfl

#print axioms Describability.sel5_1

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem sel5_2 : sel5 2 a0 a1 a2 a3 a4 = a2 := rfl

#print axioms Describability.sel5_2

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem sel5_3 : sel5 3 a0 a1 a2 a3 a4 = a3 := rfl

#print axioms Describability.sel5_3

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem sel5_4 : sel5 4 a0 a1 a2 a3 a4 = a4 := rfl

#print axioms Describability.sel5_4

end sel5

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_sel5 {β σ : Type*} [Primcodable β] [Primcodable σ] {n : β → ℕ}
    {a0 a1 a2 a3 a4 : β → σ} (hn : Primrec n) (h0 : Primrec a0) (h1 : Primrec a1)
    (h2 : Primrec a2) (h3 : Primrec a3) (h4 : Primrec a4) :
    Primrec fun b => sel5 (n b) (a0 b) (a1 b) (a2 b) (a3 b) (a4 b) :=
  Primrec.cond (Primrec.eq.decide.comp hn (Primrec.const 0)) h0 <|
  Primrec.cond (Primrec.eq.decide.comp hn (Primrec.const 1)) h1 <|
  Primrec.cond (Primrec.eq.decide.comp hn (Primrec.const 2)) h2 <|
  Primrec.cond (Primrec.eq.decide.comp hn (Primrec.const 3)) h3 h4

#print axioms Describability.primrec_sel5

/-! ### Operations on terms -/

namespace Term

/-- The value of a closed term (variables get 0, `ρ₀`). -/
def evalZ (t : Term) : ℕ := t.eval ρ₀

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_evalZ : Primrec evalZ := by
  have hg : Primrec₂ fun (_ : Unit) (p : Term × List ℕ) => some (sel5 (tag p.1) 0
      (p.2.getD 0 0 + 1) (p.2.getD 0 0 + p.2.getD 1 0) (p.2.getD 0 0 * p.2.getD 1 0) 0) := by
    have hL0 : Primrec fun p : Unit × (Term × List ℕ) => p.2.2.getD 0 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : Unit × (Term × List ℕ) => p.2.2.getD 1 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const 0) (Primrec.succ.comp hL0) (Primrec.nat_add.comp hL0 hL1)
      (Primrec.nat_mul.comp hL0 hL1) (Primrec.const 0))).to₂
  have := primrec_rec (fun (_ : Unit) t => evalZ t) hg (fun _ t => by
    cases t <;> simp [children, evalZ, eval, ρ₀])
  exact this.comp (Primrec.const ()) Primrec.id

#print axioms Describability.Term.primrec_evalZ

/-- The variable case of substitution. -/
def varCase (k m i : ℕ) : Term :=
  bif decide (i < k) then var i else bif decide (i = k) then numeral m else var (i - 1)

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_varCase : Primrec fun p : ℕ × ℕ × ℕ => varCase p.1 p.2.1 p.2.2 := by
  have hi : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  exact Primrec.cond (Primrec.nat_lt.decide.comp hi hk) (primrec_var.comp hi)
    (Primrec.cond (Primrec.eq.decide.comp hi hk)
      (primrec_numeral.comp (Primrec.fst.comp Primrec.snd))
      (primrec_var.comp (Primrec.nat_sub.comp hi (Primrec.const 1))))

#print axioms Describability.Term.primrec_varCase

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem inst_var (k m i : ℕ) : (var i).inst k m = varCase k m i := by
  simp only [inst, varCase]
  by_cases h1 : i < k
  · simp [h1]
  · by_cases h2 : i = k <;> simp [h1, h2]

#print axioms Describability.Term.inst_var

/-- Substitution `(k, m, t) ↦ t.inst k m` is primitive recursive. -/
theorem primrec_inst : Primrec₂ fun (km : ℕ × ℕ) (t : Term) => t.inst km.1 km.2 := by
  have hg : Primrec₂ fun (km : ℕ × ℕ) (p : Term × List Term) => some (sel5 (tag p.1) zero
      (succ (p.2.getD 0 default)) (add (p.2.getD 0 default) (p.2.getD 1 default))
      (mul (p.2.getD 0 default) (p.2.getD 1 default)) (varCase km.1 km.2 (vidx p.1))) := by
    have hL0 : Primrec fun p : (ℕ × ℕ) × (Term × List Term) => p.2.2.getD 0 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : (ℕ × ℕ) × (Term × List Term) => p.2.2.getD 1 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have hv : Primrec fun p : (ℕ × ℕ) × (Term × List Term) =>
        varCase p.1.1 p.1.2 (vidx p.2.1) :=
      primrec_varCase.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
        (Primrec.snd.comp Primrec.fst) (primrec_vidx.comp (Primrec.fst.comp Primrec.snd))))
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const zero) (primrec_succ.comp hL0) (primrec_add.comp hL0 hL1)
      (primrec_mul.comp hL0 hL1) hv)).to₂
  exact primrec_rec _ hg (fun km t => by
    cases t with
    | var i => simp [children, inst_var]
    | _ => simp [children, inst])

#print axioms Describability.Term.primrec_inst

/-- Bool-valued version of closedness. -/
def cb (k : ℕ) : Term → Bool
  | zero => true
  | succ t => cb k t
  | add a b => cb k a && cb k b
  | mul a b => cb k a && cb k b
  | var i => decide (i < k)

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem cb_iff (k : ℕ) (t : Term) : cb k t = true ↔ t.ClosedBelow k := by
  induction t <;> simp [cb, ClosedBelow, *]

#print axioms Describability.Term.cb_iff

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_cb : Primrec₂ cb := by
  have hg : Primrec₂ fun (k : ℕ) (p : Term × List Bool) => some (sel5 (tag p.1) true
      (p.2.getD 0 false) (p.2.getD 0 false && p.2.getD 1 false)
      (p.2.getD 0 false && p.2.getD 1 false) (decide (vidx p.1 < k))) := by
    have hL0 : Primrec fun p : ℕ × (Term × List Bool) => p.2.2.getD 0 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : ℕ × (Term × List Bool) => p.2.2.getD 1 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const true) hL0 (hand.comp hL0 hL1) (hand.comp hL0 hL1)
      (Primrec.nat_lt.decide.comp (primrec_vidx.comp (Primrec.fst.comp Primrec.snd))
        Primrec.fst))).to₂
  exact primrec_rec _ hg (fun k t => by cases t <;> simp [children, cb])

#print axioms Describability.Term.primrec_cb

end Term

/-! ## Coding of formulas -/

namespace Formula

instance : Inhabited Formula := ⟨eq .zero .zero⟩

/-- Code of formulas: 5q ↦ eq, 5q+1 ↦ lt, 5q+2 ↦ neg, 5q+3 ↦ and, 5q+4 ↦ ex. -/
def enc : Formula → ℕ
  | eq a b => 5 * Nat.pair a.enc b.enc
  | lt a b => 5 * Nat.pair a.enc b.enc + 1
  | neg φ => 5 * φ.enc + 2
  | and φ ψ => 5 * Nat.pair φ.enc ψ.enc + 3
  | ex φ => 5 * φ.enc + 4

/-- Decoding. -/
def dec (n : ℕ) : Formula :=
  if h0 : n % 5 = 0 then eq (Term.dec (n / 5).unpair.1) (Term.dec (n / 5).unpair.2)
  else if h : n % 5 = 1 then lt (Term.dec (n / 5).unpair.1) (Term.dec (n / 5).unpair.2)
  else
    have hq : n / 5 < n := by omega
    have h1 : (n / 5).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have h2 : (n / 5).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hq
    if n % 5 = 2 then neg (dec (n / 5))
    else if n % 5 = 3 then and (dec (n / 5).unpair.1) (dec (n / 5).unpair.2)
    else ex (dec (n / 5))
termination_by n

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem dec_eq (n : ℕ) : dec n =
    if n % 5 = 0 then eq (Term.dec (n / 5).unpair.1) (Term.dec (n / 5).unpair.2)
    else if n % 5 = 1 then lt (Term.dec (n / 5).unpair.1) (Term.dec (n / 5).unpair.2)
    else if n % 5 = 2 then neg (dec (n / 5))
    else if n % 5 = 3 then and (dec (n / 5).unpair.1) (dec (n / 5).unpair.2)
    else ex (dec (n / 5)) := by
  rw [dec]; rfl

#print axioms Describability.Formula.dec_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem dec_enc (φ : Formula) : dec (enc φ) = φ := by
  induction φ with
  | eq a b => rw [dec_eq]; simp [enc, Term.dec_enc]
  | lt a b => rw [dec_eq]; simp [enc, Nat.mul_add_div, Term.dec_enc]
  | neg φ ih => rw [dec_eq]; simp [enc, Nat.mul_add_div, ih]
  | and φ ψ ihφ ihψ => rw [dec_eq]; simp [enc, Nat.mul_add_div, ihφ, ihψ]
  | ex φ ih => rw [dec_eq]; simp [enc, Nat.mul_add_div, ih]

#print axioms Describability.Formula.dec_enc

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem enc_dec (n : ℕ) : enc (dec n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [dec_eq]
  split_ifs with r0 r1 r2 r3
  · simp only [enc, Term.enc_dec, Nat.pair_unpair]; omega
  · simp only [enc, Term.enc_dec, Nat.pair_unpair]; omega
  · have hq : n / 5 < n := by omega
    simp only [enc, ih _ hq]; omega
  · have hq : n / 5 < n := by omega
    have h1 : (n / 5).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have h2 : (n / 5).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hq
    simp only [enc, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
  · have hq : n / 5 < n := by omega
    simp only [enc, ih _ hq]; omega

#print axioms Describability.Formula.enc_dec

/-- `Formula ≃ ℕ`: the enumeration of sentences is part of this. -/
def equiv : Formula ≃ ℕ := ⟨enc, dec, dec_enc, enc_dec⟩

instance : Primcodable Formula := Primcodable.ofEquiv ℕ equiv

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_enc : Primrec enc := Primrec.of_equiv (e := equiv)

#print axioms Describability.Formula.primrec_enc

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_dec : Primrec dec := Primrec.of_equiv_symm (e := equiv)

#print axioms Describability.Formula.primrec_dec

/-- Immediate subformulas, with the free-variable shift (`k + 1` under ∃). -/
def childrenK : Formula × ℕ → List (Formula × ℕ)
  | (eq _ _, _) => []
  | (lt _ _, _) => []
  | (neg φ, k) => [(φ, k)]
  | (and φ ψ, k) => [(φ, k), (ψ, k)]
  | (ex φ, k) => [(φ, k + 1)]

/-- The same on codes. -/
def childCodesK (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  bif decide (p.1 % 5 ≤ 1) then [] else
  bif decide (p.1 % 5 = 2) then [(p.1 / 5, p.2)] else
  bif decide (p.1 % 5 = 3) then [((p.1 / 5).unpair.1, p.2), ((p.1 / 5).unpair.2, p.2)] else
  [(p.1 / 5, p.2 + 1)]

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem childrenK_eq (p : Formula × ℕ) :
    childrenK p = (childCodesK (enc p.1, p.2)).map fun c => (dec c.1, c.2) := by
  obtain ⟨φ, k⟩ := p
  cases φ with
  | eq a b => simp [childrenK, childCodesK, enc]
  | lt a b => simp [childrenK, childCodesK, enc]
  | neg φ => simp [childrenK, childCodesK, enc, Nat.mul_add_div, dec_enc]
  | and φ ψ => simp [childrenK, childCodesK, enc, Nat.mul_add_div, dec_enc]
  | ex φ => simp [childrenK, childCodesK, enc, Nat.mul_add_div, dec_enc]

#print axioms Describability.Formula.childrenK_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_childCodesK : Primrec childCodesK := by
  have hr : Primrec fun p : ℕ × ℕ => p.1 % 5 := Primrec.nat_mod.comp Primrec.fst (Primrec.const 5)
  have hq : Primrec fun p : ℕ × ℕ => p.1 / 5 := Primrec.nat_div.comp Primrec.fst (Primrec.const 5)
  have hk : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hsingle : ∀ {f : ℕ × ℕ → ℕ × ℕ}, Primrec f → Primrec fun p => [f p] :=
    fun h => Primrec.list_cons.comp h (Primrec.const [])
  exact Primrec.cond (Primrec.nat_le.decide.comp hr (Primrec.const 1)) (Primrec.const []) <|
    Primrec.cond (Primrec.eq.decide.comp hr (Primrec.const 2)) (hsingle (Primrec.pair hq hk)) <|
    Primrec.cond (Primrec.eq.decide.comp hr (Primrec.const 3))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp hq)) hk)
        (hsingle (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp hq)) hk)))
      (hsingle (Primrec.pair hq (Primrec.succ.comp hk)))

#print axioms Describability.Formula.primrec_childCodesK

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_childrenK : Primrec childrenK :=
  (Primrec.list_map (primrec_childCodesK.comp (Primrec.pair (primrec_enc.comp Primrec.fst)
    Primrec.snd)) (Primrec.pair (primrec_dec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p => (childrenK_eq p).symm

#print axioms Describability.Formula.primrec_childrenK

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem enc_lt_of_mem_childrenK {p q : Formula × ℕ} (h : q ∈ childrenK p) : enc q.1 < enc p.1 := by
  obtain ⟨φ, k⟩ := p
  cases φ with
  | eq _ _ => simp [childrenK] at h
  | lt _ _ => simp [childrenK] at h
  | neg φ => simp [childrenK] at h; subst h; simp [enc]; omega
  | ex φ => simp [childrenK] at h; subst h; simp [enc]; omega
  | and φ ψ =>
    simp [childrenK] at h
    have := Nat.left_le_pair (enc φ) (enc ψ)
    have := Nat.right_le_pair (enc φ) (enc ψ)
    rcases h with rfl | rfl <;> simp only [enc] <;> omega

#print axioms Describability.Formula.enc_lt_of_mem_childrenK

/-- Structural recursion (with the parameter `k` increased by one under ∃) is primitive recursive
if its step function is. -/
theorem primrec_recK {α σ : Type*} [Primcodable α] [Primcodable σ] (F : α → Formula × ℕ → σ)
    {g : α → (Formula × ℕ) × List σ → Option σ} (hg : Primrec₂ g)
    (H : ∀ a p, g a (p, (childrenK p).map (F a)) = some (F a p)) : Primrec₂ F :=
  Primrec.nat_omega_rec F (m := fun _ p => enc p.1) (l := fun _ p => childrenK p)
    (primrec_enc.comp (Primrec.fst.comp Primrec.snd)).to₂ (primrec_childrenK.comp Primrec.snd).to₂
    hg (fun _ _ _ h => enc_lt_of_mem_childrenK h) H

#print axioms Describability.Formula.primrec_recK

/-! ### Accessors -/

/-- The kind of a formula: 0 eq, 1 lt, 2 neg, 3 and, 4 ex. -/
def tag (φ : Formula) : ℕ := enc φ % 5
/-- The left term of an atomic formula. -/
def tL (φ : Formula) : Term := Term.dec (enc φ / 5).unpair.1
/-- The right term of an atomic formula. -/
def tR (φ : Formula) : Term := Term.dec (enc φ / 5).unpair.2
/-- The subformula, for ¬ and ∃. -/
def c1 (φ : Formula) : Formula := dec (enc φ / 5)
/-- The left conjunct of ∧. -/
def cL (φ : Formula) : Formula := dec (enc φ / 5).unpair.1
/-- The right conjunct of ∧. -/
def cR (φ : Formula) : Formula := dec (enc φ / 5).unpair.2

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_eq (a b : Term) : tag (eq a b) = 0 := by simp [tag, enc]

#print axioms Describability.Formula.tag_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_lt (a b : Term) : tag (lt a b) = 1 := by simp [tag, enc]

#print axioms Describability.Formula.tag_lt

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_neg (φ : Formula) : tag (neg φ) = 2 := by simp [tag, enc]

#print axioms Describability.Formula.tag_neg

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_and (φ ψ : Formula) : tag (and φ ψ) = 3 := by
  simp [tag, enc]

#print axioms Describability.Formula.tag_and

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_ex (φ : Formula) : tag (ex φ) = 4 := by simp [tag, enc]

#print axioms Describability.Formula.tag_ex

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tL_eq (a b : Term) : tL (eq a b) = a := by simp [tL, enc, Term.dec_enc]

#print axioms Describability.Formula.tL_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tR_eq (a b : Term) : tR (eq a b) = b := by simp [tR, enc, Term.dec_enc]

#print axioms Describability.Formula.tR_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tL_lt (a b : Term) : tL (lt a b) = a := by
  simp [tL, enc, Nat.mul_add_div, Term.dec_enc]

#print axioms Describability.Formula.tL_lt

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem tR_lt (a b : Term) : tR (lt a b) = b := by
  simp [tR, enc, Nat.mul_add_div, Term.dec_enc]

#print axioms Describability.Formula.tR_lt

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem c1_neg (φ : Formula) : c1 (neg φ) = φ := by simp [c1, enc, Nat.mul_add_div, dec_enc]

#print axioms Describability.Formula.c1_neg

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem c1_ex (φ : Formula) : c1 (ex φ) = φ := by simp [c1, enc, Nat.mul_add_div, dec_enc]

#print axioms Describability.Formula.c1_ex

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem cL_and (φ ψ : Formula) : cL (and φ ψ) = φ := by
  simp [cL, enc, Nat.mul_add_div, dec_enc]

#print axioms Describability.Formula.cL_and

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
@[simp] theorem cR_and (φ ψ : Formula) : cR (and φ ψ) = ψ := by
  simp [cR, enc, Nat.mul_add_div, dec_enc]

#print axioms Describability.Formula.cR_and

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_tag : Primrec tag := Primrec.nat_mod.comp primrec_enc (Primrec.const 5)

#print axioms Describability.Formula.primrec_tag

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_q : Primrec fun φ : Formula => enc φ / 5 :=
  Primrec.nat_div.comp primrec_enc (Primrec.const 5)

#print axioms Describability.Formula.primrec_q

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_tL : Primrec tL :=
  Term.primrec_dec.comp (Primrec.fst.comp (Primrec.unpair.comp primrec_q))

#print axioms Describability.Formula.primrec_tL

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_tR : Primrec tR :=
  Term.primrec_dec.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_q))

#print axioms Describability.Formula.primrec_tR

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_c1 : Primrec c1 := primrec_dec.comp primrec_q

#print axioms Describability.Formula.primrec_c1

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_cL : Primrec cL := primrec_dec.comp (Primrec.fst.comp (Primrec.unpair.comp primrec_q))

#print axioms Describability.Formula.primrec_cL

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_cR : Primrec cR := primrec_dec.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_q))

#print axioms Describability.Formula.primrec_cR

/-! ### Constructors -/

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_eq : Primrec₂ eq :=
  (primrec_dec.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (Term.primrec_enc.comp Primrec.fst)
      (Term.primrec_enc.comp Primrec.snd)))).of_eq fun p => dec_enc (eq p.1 p.2)

#print axioms Describability.Formula.primrec_eq

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_lt : Primrec₂ lt :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (Term.primrec_enc.comp Primrec.fst)
      (Term.primrec_enc.comp Primrec.snd))) (Primrec.const 1))).of_eq
    fun p => dec_enc (lt p.1 p.2)

#print axioms Describability.Formula.primrec_lt

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_neg : Primrec neg :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) primrec_enc)
    (Primrec.const 2))).of_eq fun φ => dec_enc (neg φ)

#print axioms Describability.Formula.primrec_neg

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_and : Primrec₂ and :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (primrec_enc.comp Primrec.fst) (primrec_enc.comp Primrec.snd)))
    (Primrec.const 3))).of_eq fun p => dec_enc (and p.1 p.2)

#print axioms Describability.Formula.primrec_and

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_ex : Primrec ex :=
  (primrec_dec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) primrec_enc)
    (Primrec.const 4))).of_eq fun φ => dec_enc (ex φ)

#print axioms Describability.Formula.primrec_ex

/-! ### Operations on formulas -/

/-- Substitution `(m, φ, k) ↦ φ.inst k m` is primitive recursive. -/
theorem primrec_inst : Primrec₂ fun (m : ℕ) (p : Formula × ℕ) => p.1.inst p.2 m := by
  have hg : Primrec₂ fun (m : ℕ) (q : (Formula × ℕ) × List Formula) => some (sel5 (tag q.1.1)
      (eq (q.1.1.tL.inst q.1.2 m) (q.1.1.tR.inst q.1.2 m))
      (lt (q.1.1.tL.inst q.1.2 m) (q.1.1.tR.inst q.1.2 m))
      (neg (q.2.getD 0 default)) (and (q.2.getD 0 default) (q.2.getD 1 default))
      (ex (q.2.getD 0 default))) := by
    have hφ : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hk : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hL0 : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) => q.2.2.getD 0 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) => q.2.2.getD 1 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have hiL : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) =>
        q.2.1.1.tL.inst q.2.1.2 q.1 :=
      Term.primrec_inst.comp (Primrec.pair hk Primrec.fst) (primrec_tL.comp hφ)
    have hiR : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) =>
        q.2.1.1.tR.inst q.2.1.2 q.1 :=
      Term.primrec_inst.comp (Primrec.pair hk Primrec.fst) (primrec_tR.comp hφ)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ)
      (primrec_eq.comp hiL hiR) (primrec_lt.comp hiL hiR) (primrec_neg.comp hL0)
      (primrec_and.comp hL0 hL1) (primrec_ex.comp hL0))).to₂
  exact primrec_recK _ hg (fun m p => by
    obtain ⟨φ, k⟩ := p
    cases φ <;> simp [childrenK, inst])

#print axioms Describability.Formula.primrec_inst

/-- Bool-valued version of closedness. -/
def cb (k : ℕ) : Formula → Bool
  | eq a b => Term.cb k a && Term.cb k b
  | lt a b => Term.cb k a && Term.cb k b
  | neg φ => cb k φ
  | and φ ψ => cb k φ && cb k ψ
  | ex φ => cb (k + 1) φ

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem cb_iff (k : ℕ) (φ : Formula) : cb k φ = true ↔ φ.ClosedBelow k := by
  induction φ generalizing k <;> simp [cb, ClosedBelow, Term.cb_iff, *]

#print axioms Describability.Formula.cb_iff

instance (k : ℕ) : DecidablePred (ClosedBelow k) := fun φ => decidable_of_iff _ (cb_iff k φ)

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_cb : Primrec₂ fun (_ : Unit) (p : Formula × ℕ) => cb p.2 p.1 := by
  have hg : Primrec₂ fun (_ : Unit) (q : (Formula × ℕ) × List Bool) => some (sel5 (tag q.1.1)
      (Term.cb q.1.2 q.1.1.tL && Term.cb q.1.2 q.1.1.tR)
      (Term.cb q.1.2 q.1.1.tL && Term.cb q.1.2 q.1.1.tR)
      (q.2.getD 0 false) (q.2.getD 0 false && q.2.getD 1 false) (q.2.getD 0 false)) := by
    have hφ : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hk : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hL0 : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.2.getD 0 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.2.getD 1 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    have hat : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) =>
        Term.cb q.2.1.2 q.2.1.1.tL && Term.cb q.2.1.2 q.2.1.1.tR :=
      hand.comp (Term.primrec_cb.comp hk (primrec_tL.comp hφ))
        (Term.primrec_cb.comp hk (primrec_tR.comp hφ))
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ) hat hat hL0
      (hand.comp hL0 hL1) hL0)).to₂
  exact primrec_recK _ hg (fun _ p => by
    obtain ⟨φ, k⟩ := p
    cases φ <;> simp [childrenK, cb])

#print axioms Describability.Formula.primrec_cb

/-- The truth value of an atomic formula (with closed terms; `false` for other formulas). -/
def truthA (φ : Formula) : Bool :=
  sel5 (tag φ) (decide (φ.tL.evalZ = φ.tR.evalZ)) (decide (φ.tL.evalZ < φ.tR.evalZ))
    false false false

-- Auxiliary lemma for the Gödel numbering (Proposition 13, Lemma 11, Proposition 12); no separate counterpart in the paper (formalization tool).
theorem primrec_truthA : Primrec truthA :=
  primrec_sel5 primrec_tag
    (Primrec.eq.decide.comp (Term.primrec_evalZ.comp primrec_tL)
      (Term.primrec_evalZ.comp primrec_tR))
    (Primrec.nat_lt.decide.comp (Term.primrec_evalZ.comp primrec_tL)
      (Term.primrec_evalZ.comp primrec_tR))
    (Primrec.const false) (Primrec.const false) (Primrec.const false)

#print axioms Describability.Formula.primrec_truthA

end Formula

end Describability
