import Bridge2

/-!
# The arithmetic syntax of the specification and of the repository

The specification has named variables, the repository de Bruijn indices. This file contains the
translation `un`, its semantic correctness, and the computability of everything on codes.

* `un`: a named formula ↦ the repository's formula; a free variable x becomes the index x.
* `raw`: every repository formula is read as a raw syntax tree of a named formula. This gives a
  computable type of names for the named formulas, although `ArithFormula` has only an `Encodable`
  instance. `rawCode` and `unR` (the code and the translation of the named formula) are primitive
  recursive.
-/

open Describability Describability.Formula

namespace Bridge2

/-! ## Terms -/

/-- The terms of the two languages are the same trees. -/
def tm : ArithTerm → Term
  | .var x => .var x
  | .zero => .zero
  | .succ t => .succ (tm t)
  | .add t u => .add (tm t) (tm u)
  | .mul t u => .mul (tm t) (tm u)

/-- The inverse of `tm`. -/
def nt : Term → ArithTerm
  | .var x => .var x
  | .zero => .zero
  | .succ t => .succ (nt t)
  | .add t u => .add (nt t) (nt u)
  | .mul t u => .mul (nt t) (nt u)

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
@[simp] theorem tm_nt (t : Term) : tm (nt t) = t := by
  induction t <;> simp [tm, nt, *]

#print axioms Bridge2.tm_nt

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
@[simp] theorem nt_tm (t : ArithTerm) : nt (tm t) = t := by
  induction t <;> simp [tm, nt, *]

#print axioms Bridge2.nt_tm

/-- The specification's code of a term. -/
def codeT (t : Term) : ℕ := Encodable.encode (nt t)

/-- One node of the tree code used by `deriving Encodable`: the constructor index and the codes of
the arguments (`s` for one, `d` for two arguments). -/
def node0 (i : ℕ) : ℕ := Nat.pair (Nat.pair 0 i + 1) (Nat.pair 0 0)
/-- See `node0`. -/
def node1 (i a : ℕ) : ℕ := Nat.pair (Nat.pair 0 i + 1) (Nat.pair (a + 1) (Nat.pair 0 0))
/-- See `node0`. -/
def node2 (i a b : ℕ) : ℕ :=
  Nat.pair (Nat.pair 0 i + 1) (Nat.pair (a + 1) (Nat.pair (b + 1) (Nat.pair 0 0)))

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
theorem primrec_node1 (i : ℕ) : Primrec (node1 i) :=
  Primrec₂.natPair.comp (Primrec.const _)
    (Primrec₂.natPair.comp Primrec.succ (Primrec.const _))

#print axioms Bridge2.primrec_node1

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
theorem primrec_node2 (i : ℕ) : Primrec₂ (node2 i) :=
  Primrec₂.natPair.comp (Primrec.const _)
    (Primrec₂.natPair.comp (Primrec.succ.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.succ.comp Primrec.snd) (Primrec.const _)))

#print axioms Bridge2.primrec_node2

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
theorem primrec_codeT : Primrec codeT := by
  have hg : Primrec₂ fun (_ : Unit) (p : Term × List ℕ) => some (sel5 (Term.tag p.1) (node0 1)
      (node1 2 (p.2.getD 0 0)) (node2 3 (p.2.getD 0 0) (p.2.getD 1 0))
      (node2 4 (p.2.getD 0 0) (p.2.getD 1 0)) (node1 0 (Nat.pair 0 (Term.vidx p.1)))) := by
    have hL0 : Primrec fun p : Unit × (Term × List ℕ) => p.2.2.getD 0 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : Unit × (Term × List ℕ) => p.2.2.getD 1 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (Term.primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const _) ((primrec_node1 2).comp hL0) ((primrec_node2 3).comp hL0 hL1)
      ((primrec_node2 4).comp hL0 hL1) ((primrec_node1 0).comp (Primrec₂.natPair.comp
        (Primrec.const 0) (Term.primrec_vidx.comp (Primrec.fst.comp Primrec.snd)))))).to₂
  exact (Term.primrec_rec (fun (_ : Unit) t => codeT t) hg (fun _ t => by
    cases t <;> simp [Term.children, codeT, nt] <;> rfl)).comp (Primrec.const ()) Primrec.id

#print axioms Bridge2.primrec_codeT

/-! ## The translation of formulas -/

/-- What happens to the free indices when the variable named x is bound: x becomes the new index 0,
the others move up. -/
def bnd (x y : ℕ) : ℕ := if y = x then 0 else y + 1

/-- Named formula ↦ de Bruijn formula. A free variable x is the index x. -/
def un : ArithFormula → Formula
  | .eq t u => .eq (tm t) (tm u)
  | .lt t u => .lt (tm t) (tm u)
  | .neg φ => .neg (un φ)
  | .and φ ψ => .and (un φ) (un ψ)
  | .exists x φ => .ex ((un φ).rename (bnd x))

/-- The same renaming under k further binders. -/
def bndK (x k i : ℕ) : ℕ :=
  bif decide (i < k) then i else bif decide (i = k + x) then k else i + 1

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem bndK_zero (x : ℕ) : bndK x 0 = bnd x := by
  funext i; simp [bndK, bnd]

#print axioms Bridge2.bndK_zero

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem liftRen_bndK (x k : ℕ) : liftRen (bndK x k) = bndK x (k + 1) := by
  funext i
  cases i with
  | zero => simp [liftRen, bndK]
  | succ i =>
    simp only [liftRen, bndK, Bool.cond_decide]
    split_ifs <;> omega

#print axioms Bridge2.liftRen_bndK

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem primrec_bndK : Primrec fun p : (ℕ × ℕ) × ℕ => bndK p.1.1 p.1.2 p.2 := by
  have hx : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hi : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  exact Primrec.cond (Primrec.nat_lt.decide.comp hi hk) hi
    (Primrec.cond (Primrec.eq.decide.comp hi (Primrec.nat_add.comp hk hx)) hk
      (Primrec.succ.comp hi))

#print axioms Bridge2.primrec_bndK

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem primrec_renT : Primrec₂ fun (a : ℕ × ℕ) (t : Term) => t.rename (bndK a.1 a.2) := by
  have hg : Primrec₂ fun (a : ℕ × ℕ) (p : Term × List Term) => some (sel5 (Term.tag p.1) Term.zero
      (Term.succ (p.2.getD 0 default)) (Term.add (p.2.getD 0 default) (p.2.getD 1 default))
      (Term.mul (p.2.getD 0 default) (p.2.getD 1 default))
      (Term.var (bndK a.1 a.2 (Term.vidx p.1)))) := by
    have hL0 : Primrec fun p : (ℕ × ℕ) × (Term × List Term) => p.2.2.getD 0 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : (ℕ × ℕ) × (Term × List Term) => p.2.2.getD 1 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (Term.primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const Term.zero) (Term.primrec_succ.comp hL0)
      (Term.primrec_add.comp hL0 hL1) (Term.primrec_mul.comp hL0 hL1)
      (Term.primrec_var.comp (primrec_bndK.comp (Primrec.pair Primrec.fst
        (Term.primrec_vidx.comp (Primrec.fst.comp Primrec.snd))))))).to₂
  exact Term.primrec_rec _ hg (fun a t => by cases t <;> simp [Term.children, Term.rename])

#print axioms Bridge2.primrec_renT

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem primrec_renK : Primrec₂ fun (x : ℕ) (p : Formula × ℕ) => p.1.rename (bndK x p.2) := by
  have hg : Primrec₂ fun (x : ℕ) (q : (Formula × ℕ) × List Formula) => some (sel5 (tag q.1.1)
      (eq (q.1.1.tL.rename (bndK x q.1.2)) (q.1.1.tR.rename (bndK x q.1.2)))
      (lt (q.1.1.tL.rename (bndK x q.1.2)) (q.1.1.tR.rename (bndK x q.1.2)))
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
    have ha : Primrec fun q : ℕ × ((Formula × ℕ) × List Formula) => (q.1, q.2.1.2) :=
      Primrec.pair Primrec.fst hk
    have hiL := primrec_renT.comp ha (primrec_tL.comp hφ)
    have hiR := primrec_renT.comp ha (primrec_tR.comp hφ)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ)
      (primrec_eq.comp hiL hiR) (primrec_lt.comp hiL hiR) (primrec_neg.comp hL0)
      (primrec_and.comp hL0 hL1) (primrec_ex.comp hL0))).to₂
  exact primrec_recK _ hg (fun x p => by
    obtain ⟨φ, k⟩ := p
    cases φ <;> simp [childrenK, Formula.rename, liftRen_bndK])

#print axioms Bridge2.primrec_renK

/-! ## Raw trees -/

/-- The name of the variable in the raw tree of a quantifier. -/
def nm (φ : Formula) : ℕ := Term.vidx (tL (c1 φ))

/-- Reads a repository formula as a raw tree of a named formula: `(∃ (x = 0)) ∧ φ` stands for
∃x φ (a bare ∃ does not occur otherwise). -/
def raw : Formula → ArithFormula
  | .eq a b => .eq (nt a) (nt b)
  | .lt a b => .lt (nt a) (nt b)
  | .neg φ => .neg (raw φ)
  | .and a b => if tag a = 4 then .exists (nm a) (raw b) else .and (raw a) (raw b)
  | .ex _ => .eq .zero .zero

/-- The marker of the quantifier ∃x in a raw tree. -/
def mk (x : ℕ) : Formula := .ex (.eq (.var x) .zero)

/-- The raw tree of a named formula. -/
def rep : ArithFormula → Formula
  | .eq t u => .eq (tm t) (tm u)
  | .lt t u => .lt (tm t) (tm u)
  | .neg φ => .neg (rep φ)
  | .and φ ψ => .and (rep φ) (rep ψ)
  | .exists x φ => .and (mk x) (rep φ)

-- Auxiliary lemma for the raw trees (Lemma 11, Proposition 12).
theorem tag_rep (φ : ArithFormula) : tag (rep φ) ≠ 4 := by
  cases φ <;> simp [rep]

#print axioms Bridge2.tag_rep

-- Auxiliary lemma for the raw trees (Lemma 11, Proposition 12).
@[simp] theorem nm_mk (x : ℕ) : nm (mk x) = x := by simp [nm, mk]

#print axioms Bridge2.nm_mk

-- Auxiliary lemma for the raw trees (Lemma 11, Proposition 12).
@[simp] theorem raw_rep (φ : ArithFormula) : raw (rep φ) = φ := by
  induction φ with
  | eq t u => simp [rep, raw]
  | lt t u => simp [rep, raw]
  | neg φ ih => simp [rep, raw, ih]
  | and φ ψ ih1 ih2 => simp [rep, raw, tag_rep, ih1, ih2]
  | «exists» x φ ih => simp [rep, raw, ih, show tag (mk x) = 4 by simp [mk]]

#print axioms Bridge2.raw_rep

/-- The specification's code of the named formula with the given raw tree. -/
def rawCode (φ : Formula) : ℕ := Encodable.encode (raw φ)

/-- The step of a recursion on raw trees at a conjunction: quantifier or real conjunction. -/
theorem primrec_nm : Primrec nm := Term.primrec_vidx.comp (primrec_tL.comp primrec_c1)

#print axioms Bridge2.primrec_nm

section rec
variable {σ : Type} [Primcodable σ]

theorem getD_primrec (d : σ) (i : ℕ) :
    Primrec fun q : Unit × ((Formula × ℕ) × List σ) => q.2.2.getD i d :=
  (Primrec.list_getD d).comp (Primrec.snd.comp Primrec.snd) (Primrec.const i)

#print axioms Bridge2.getD_primrec

/-- Recursion on raw trees: a function given by primitive recursive clauses is primitive
recursive. -/
theorem primrec_rawRec (F : Formula → σ) (d : σ) {fa fl : Term → Term → σ} {fn : σ → σ}
    {fe : ℕ → σ → σ} {fc : σ → σ → σ} {f0 : σ} (ha : Primrec₂ fa) (hl : Primrec₂ fl)
    (hn : Primrec fn) (he : Primrec₂ fe) (hc : Primrec₂ fc)
    (H1 : ∀ a b, F (.eq a b) = fa a b) (H2 : ∀ a b, F (.lt a b) = fl a b)
    (H3 : ∀ φ, F (.neg φ) = fn (F φ))
    (H4 : ∀ a b, F (.and a b) = if tag a = 4 then fe (nm a) (F b) else fc (F a) (F b))
    (H5 : ∀ φ, F (.ex φ) = f0) : Primrec F := by
  have hg : Primrec₂ fun (_ : Unit) (q : (Formula × ℕ) × List σ) => some (sel5 (tag q.1.1)
      (fa q.1.1.tL q.1.1.tR) (fl q.1.1.tL q.1.1.tR) (fn (q.2.getD 0 d))
      (bif decide (tag q.1.1.cL = 4) then fe (nm q.1.1.cL) (q.2.getD 1 d)
        else fc (q.2.getD 0 d) (q.2.getD 1 d)) f0) := by
    have hφ : Primrec fun q : Unit × ((Formula × ℕ) × List σ) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have h0 := getD_primrec (σ := σ) d 0
    have h1 := getD_primrec (σ := σ) d 1
    have hL := primrec_cL.comp hφ
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ)
      (ha.comp (primrec_tL.comp hφ) (primrec_tR.comp hφ))
      (hl.comp (primrec_tL.comp hφ) (primrec_tR.comp hφ)) (hn.comp h0)
      (Primrec.cond (Primrec.eq.decide.comp (primrec_tag.comp hL) (Primrec.const 4))
        (he.comp (primrec_nm.comp hL) h1) (hc.comp h0 h1)) (Primrec.const f0))).to₂
  exact (primrec_recK (fun (_ : Unit) p => F p.1) hg (fun _ p => by
    obtain ⟨φ, k⟩ := p
    cases φ <;> simp [childrenK, H1, H2, H3, H4, H5])).comp (Primrec.const ())
      (Primrec.pair Primrec.id (Primrec.const 0))

#print axioms Bridge2.primrec_rawRec

end rec

/-- The code of the named formula is a primitive recursive function of the raw tree. -/
theorem primrec_rawCode : Primrec rawCode := by
  have hT : Primrec₂ fun a b : Term => (codeT a, codeT b) :=
    Primrec.pair (primrec_codeT.comp Primrec.fst) (primrec_codeT.comp Primrec.snd)
  have hat : ∀ i, Primrec₂ fun a b : Term =>
      node2 i (Nat.pair 0 (codeT a)) (Nat.pair 0 (codeT b)) := fun i =>
    (primrec_node2 i).comp
      (Primrec₂.natPair.comp (Primrec.const 0) (primrec_codeT.comp Primrec.fst))
      (Primrec₂.natPair.comp (Primrec.const 0) (primrec_codeT.comp Primrec.snd))
  have hex : Primrec₂ fun x c : ℕ => node2 4 (Nat.pair 0 x) c :=
    (primrec_node2 4).comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.fst) Primrec.snd
  refine primrec_rawRec rawCode 0 (hat 0) (hat 1) (primrec_node1 2) hex (primrec_node2 3)
    (f0 := rawCode (.ex (.eq .zero .zero))) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun a b => ?_) (fun _ => rfl)
  by_cases h : tag a = 4
  · simp only [rawCode, raw, h, ite_true]; rfl
  · simp only [rawCode, raw, h, ite_false]; rfl

#print axioms Bridge2.primrec_rawCode

/-- The translation of the named formula with the given raw tree. -/
def unR (φ : Formula) : Formula := un (raw φ)

/-- The translation is a primitive recursive function of the raw tree. -/
theorem primrec_unR : Primrec unR := by
  have hex : Primrec₂ fun (x : ℕ) (φ : Formula) => Formula.ex (φ.rename (bnd x)) :=
    (primrec_ex.comp (primrec_renK.comp Primrec.fst (Primrec.pair Primrec.snd
      (Primrec.const 0)))).of_eq fun p => by simp [bndK_zero]
  refine primrec_rawRec unR default primrec_eq primrec_lt primrec_neg hex primrec_and
    (f0 := .eq .zero .zero) (fun _ _ => by simp [unR, raw, un]) (fun _ _ => by simp [unR, raw, un])
    (fun _ => rfl) (fun a b => ?_) (fun _ => rfl)
  by_cases h : tag a = 4 <;> simp [unR, raw, h, un]

#print axioms Bridge2.primrec_unR

/-- The canonical raw tree. -/
def can (φ : Formula) : Formula := rep (raw φ)

-- Auxiliary lemma for the raw trees (Proposition 12).
theorem primrec_can : Primrec can := by
  have hmk : Primrec mk := primrec_ex.comp (primrec_eq.comp Term.primrec_var (Primrec.const _))
  have hex : Primrec₂ fun (x : ℕ) (φ : Formula) => Formula.and (mk x) φ :=
    primrec_and.comp (hmk.comp Primrec.fst) Primrec.snd
  refine primrec_rawRec can default primrec_eq primrec_lt primrec_neg hex primrec_and
    (f0 := .eq .zero .zero) (fun _ _ => by simp [can, raw, rep]) (fun _ _ => by simp [can, raw, rep])
    (fun _ => rfl) (fun a b => ?_) (fun _ => rfl)
  by_cases h : tag a = 4 <;> simp [can, raw, h, rep]

#print axioms Bridge2.primrec_can

/-! ## Decoding

`Encodable.decode` accepts only the codes that `Encodable.encode` produces. The functions made by
`deriving Encodable` have no usable names, so they are read off from the instances. -/

open Lean Elab Term Meta in
/-- The type-to-tree (0) and the tree-to-type (1) function inside an instance made by
`deriving Encodable`. -/
elab "tree_fun " i:ident b:num : term => do
  let some v := (← getConstInfo (← realizeGlobalConstNoOverload i)).value? | throwError "no value"
  let args := (← whnfR v).getAppArgs
  return args[args.size - 3 + b.getNat]!

open private S S_equiv S.nat S.cons from Mathlib.Tactic.DeriveEncodable

private abbrev toT : ArithTerm → S := tree_fun instEncodableArithTerm 0
private abbrev ofT : S → Option ArithTerm := tree_fun instEncodableArithTerm 1
private abbrev toF : ArithFormula → S := tree_fun instEncodableArithFormula 0
private abbrev ofF : S → Option ArithFormula := tree_fun instEncodableArithFormula 1

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toT_succ {x : S} {t : ArithTerm} (ihx : ∀ t, ofT x = some t → toT t = x)
    (h : ofT (S.cons (S.nat 2) (S.cons x (S.nat 0))) = some t) :
    toT t = S.cons (S.nat 2) (S.cons x (S.nat 0)) := by
  have h' : (match ofT x with
      | some a => some (ArithTerm.succ a)
      | _ => none) = some t := h
  cases hx : ofT x with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    rw [hx] at h'
    cases h'
    show S.cons (S.nat 2) (S.cons (toT a) (S.nat 0)) = _
    rw [ihx a hx]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toT_add {x y : S} {t : ArithTerm} (ihx : ∀ t, ofT x = some t → toT t = x)
    (ihy : ∀ t, ofT y = some t → toT t = y)
    (h : ofT (S.cons (S.nat 3) (S.cons x (S.cons y (S.nat 0)))) = some t) :
    toT t = S.cons (S.nat 3) (S.cons x (S.cons y (S.nat 0))) := by
  have h' : (match ofT x, ofT y with
      | some a, some b => some (ArithTerm.add a b)
      | _, _ => none) = some t := h
  cases hx : ofT x with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    cases hy : ofT y with
    | none => rw [hx, hy] at h'; exact nomatch h'
    | some b =>
      rw [hx, hy] at h'
      cases h'
      show S.cons (S.nat 3) (S.cons (toT a) (S.cons (toT b) (S.nat 0))) = _
      rw [ihx a hx, ihy b hy]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toT_mul {x y : S} {t : ArithTerm} (ihx : ∀ t, ofT x = some t → toT t = x)
    (ihy : ∀ t, ofT y = some t → toT t = y)
    (h : ofT (S.cons (S.nat 4) (S.cons x (S.cons y (S.nat 0)))) = some t) :
    toT t = S.cons (S.nat 4) (S.cons x (S.cons y (S.nat 0))) := by
  have h' : (match ofT x, ofT y with
      | some a, some b => some (ArithTerm.mul a b)
      | _, _ => none) = some t := h
  cases hx : ofT x with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    cases hy : ofT y with
    | none => rw [hx, hy] at h'; exact nomatch h'
    | some b =>
      rw [hx, hy] at h'
      cases h'
      show S.cons (S.nat 4) (S.cons (toT a) (S.cons (toT b) (S.nat 0))) = _
      rw [ihx a hx, ihy b hy]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toT_of (k : ℕ) : ∀ s, sizeOf s < k → ∀ t, ofT s = some t → toT t = s := by
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs t h
    rcases s with n | ⟨i | ⟨_, _⟩, b⟩ <;> try exact nomatch (show none = some t from h)
    match i, b, hs, h with
    | 0, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.cons _ _) _, _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.cons _ _), _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.nat (_ + 1)), _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat m) (S.nat 0), _, h => cases (show some (ArithTerm.var m) = some t from h); rfl
    | 1, S.nat 0, _, h => cases (show some ArithTerm.zero = some t from h); rfl
    | 1, S.nat (_ + 1), _, h => exact nomatch (show none = some t from h)
    | 1, S.cons _ _, _, h => exact nomatch (show none = some t from h)
    | 2, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 2, S.cons _ (S.nat (_ + 1)), _, h => exact nomatch (show none = some t from h)
    | 2, S.cons _ (S.cons _ _), _, h => exact nomatch (show none = some t from h)
    | 2, S.cons x (S.nat 0), hs, h =>
      exact toT_succ (ih x (by simp at hs; omega)) h
    | 3, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 3, S.cons _ (S.nat _), _, h => exact nomatch (show none = some t from h)
    | 3, S.cons _ (S.cons _ (S.nat (_ + 1))), _, h => exact nomatch (show none = some t from h)
    | 3, S.cons _ (S.cons _ (S.cons _ _)), _, h => exact nomatch (show none = some t from h)
    | 3, S.cons x (S.cons y (S.nat 0)), hs, h =>
      exact toT_add (ih x (by simp at hs; omega)) (ih y (by simp at hs; omega)) h
    | 4, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 4, S.cons _ (S.nat _), _, h => exact nomatch (show none = some t from h)
    | 4, S.cons _ (S.cons _ (S.nat (_ + 1))), _, h => exact nomatch (show none = some t from h)
    | 4, S.cons _ (S.cons _ (S.cons _ _)), _, h => exact nomatch (show none = some t from h)
    | 4, S.cons x (S.cons y (S.nat 0)), hs, h =>
      exact toT_mul (ih x (by simp at hs; omega)) (ih y (by simp at hs; omega)) h
    | _ + 5, _, _, h => exact nomatch (show none = some t from h)

/-- A number that decodes to a term is the code of that term. -/
theorem encodeT_of_decode {n : ℕ} {t : ArithTerm}
    (h : (Encodable.decode n : Option ArithTerm) = some t) : Encodable.encode t = n := by
  have h1 : toT t = S_equiv.symm n := toT_of _ _ (Nat.lt_succ_self _) t h
  show S_equiv (toT t) = n
  rw [h1, Equiv.apply_symm_apply]

#print axioms Bridge2.encodeT_of_decode

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toF_neg {x : S} {t : ArithFormula} (ihx : ∀ t, ofF x = some t → toF t = x)
    (h : ofF (S.cons (S.nat 2) (S.cons x (S.nat 0))) = some t) :
    toF t = S.cons (S.nat 2) (S.cons x (S.nat 0)) := by
  have h' : (match ofF x with
      | some a => some (ArithFormula.neg a)
      | _ => none) = some t := h
  cases hx : ofF x with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    rw [hx] at h'
    cases h'
    show S.cons (S.nat 2) (S.cons (toF a) (S.nat 0)) = _
    rw [ihx a hx]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toF_and {x y : S} {t : ArithFormula} (ihx : ∀ t, ofF x = some t → toF t = x)
    (ihy : ∀ t, ofF y = some t → toF t = y)
    (h : ofF (S.cons (S.nat 3) (S.cons x (S.cons y (S.nat 0)))) = some t) :
    toF t = S.cons (S.nat 3) (S.cons x (S.cons y (S.nat 0))) := by
  have h' : (match ofF x, ofF y with
      | some a, some b => some (ArithFormula.and a b)
      | _, _ => none) = some t := h
  cases hx : ofF x with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    cases hy : ofF y with
    | none => rw [hx, hy] at h'; exact nomatch h'
    | some b =>
      rw [hx, hy] at h'
      cases h'
      show S.cons (S.nat 3) (S.cons (toF a) (S.cons (toF b) (S.nat 0))) = _
      rw [ihx a hx, ihy b hy]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toF_exists {m : ℕ} {y : S} {t : ArithFormula}
    (ihy : ∀ t, ofF y = some t → toF t = y)
    (h : ofF (S.cons (S.nat 4) (S.cons (S.nat m) (S.cons y (S.nat 0)))) = some t) :
    toF t = S.cons (S.nat 4) (S.cons (S.nat m) (S.cons y (S.nat 0))) := by
  have h' : (match (some m : Option ℕ), ofF y with
      | some a, some b => some (ArithFormula.exists a b)
      | _, _ => none) = some t := h
  cases hy : ofF y with
  | none => rw [hy] at h'; exact nomatch h'
  | some b =>
    rw [hy] at h'
    cases h'
    show S.cons (S.nat 4) (S.cons (S.nat m) (S.cons (toF b) (S.nat 0))) = _
    rw [ihy b hy]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toF_eq {x y : ℕ} {t : ArithFormula}
    (h : ofF (S.cons (S.nat 0) (S.cons (S.nat x) (S.cons (S.nat y) (S.nat 0)))) = some t) :
    toF t = S.cons (S.nat 0) (S.cons (S.nat x) (S.cons (S.nat y) (S.nat 0))) := by
  have h' : (match (Encodable.decode x : Option ArithTerm),
      (Encodable.decode y : Option ArithTerm) with
      | some a, some b => some (ArithFormula.eq a b)
      | _, _ => none) = some t := h
  cases hx : (Encodable.decode x : Option ArithTerm) with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    cases hy : (Encodable.decode y : Option ArithTerm) with
    | none => rw [hx, hy] at h'; exact nomatch h'
    | some b =>
      rw [hx, hy] at h'
      cases h'
      show S.cons (S.nat 0) (S.cons (S.nat (Encodable.encode a))
        (S.cons (S.nat (Encodable.encode b)) (S.nat 0))) = _
      rw [encodeT_of_decode hx, encodeT_of_decode hy]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toF_lt {x y : ℕ} {t : ArithFormula}
    (h : ofF (S.cons (S.nat 1) (S.cons (S.nat x) (S.cons (S.nat y) (S.nat 0)))) = some t) :
    toF t = S.cons (S.nat 1) (S.cons (S.nat x) (S.cons (S.nat y) (S.nat 0))) := by
  have h' : (match (Encodable.decode x : Option ArithTerm),
      (Encodable.decode y : Option ArithTerm) with
      | some a, some b => some (ArithFormula.lt a b)
      | _, _ => none) = some t := h
  cases hx : (Encodable.decode x : Option ArithTerm) with
  | none => rw [hx] at h'; exact nomatch h'
  | some a =>
    cases hy : (Encodable.decode y : Option ArithTerm) with
    | none => rw [hx, hy] at h'; exact nomatch h'
    | some b =>
      rw [hx, hy] at h'
      cases h'
      show S.cons (S.nat 1) (S.cons (S.nat (Encodable.encode a))
        (S.cons (S.nat (Encodable.encode b)) (S.nat 0))) = _
      rw [encodeT_of_decode hx, encodeT_of_decode hy]

-- Auxiliary lemma for the codes of the specification (Lemma 11, Proposition 12).
private theorem toF_of (k : ℕ) : ∀ s, sizeOf s < k → ∀ t, ofF s = some t → toF t = s := by
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs t h
    rcases s with n | ⟨i | ⟨_, _⟩, b⟩ <;> try exact nomatch (show none = some t from h)
    match i, b, hs, h with
    | 0, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.cons _ _) _, _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.nat _), _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.cons (S.cons _ _) _), _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.cons (S.nat _) (S.cons _ _)), _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.cons (S.nat _) (S.nat (_ + 1))), _, h => exact nomatch (show none = some t from h)
    | 0, S.cons (S.nat _) (S.cons (S.nat _) (S.nat 0)), _, h => exact toF_eq h
    | 1, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 1, S.cons (S.cons _ _) _, _, h => exact nomatch (show none = some t from h)
    | 1, S.cons (S.nat _) (S.nat _), _, h => exact nomatch (show none = some t from h)
    | 1, S.cons (S.nat _) (S.cons (S.cons _ _) _), _, h => exact nomatch (show none = some t from h)
    | 1, S.cons (S.nat _) (S.cons (S.nat _) (S.cons _ _)), _, h => exact nomatch (show none = some t from h)
    | 1, S.cons (S.nat _) (S.cons (S.nat _) (S.nat (_ + 1))), _, h => exact nomatch (show none = some t from h)
    | 1, S.cons (S.nat _) (S.cons (S.nat _) (S.nat 0)), _, h => exact toF_lt h
    | 2, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 2, S.cons _ (S.nat (_ + 1)), _, h => exact nomatch (show none = some t from h)
    | 2, S.cons _ (S.cons _ _), _, h => exact nomatch (show none = some t from h)
    | 2, S.cons x (S.nat 0), hs, h => exact toF_neg (ih x (by simp at hs; omega)) h
    | 3, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 3, S.cons _ (S.nat _), _, h => exact nomatch (show none = some t from h)
    | 3, S.cons _ (S.cons _ (S.nat (_ + 1))), _, h => exact nomatch (show none = some t from h)
    | 3, S.cons _ (S.cons _ (S.cons _ _)), _, h => exact nomatch (show none = some t from h)
    | 3, S.cons x (S.cons y (S.nat 0)), hs, h =>
      exact toF_and (ih x (by simp at hs; omega)) (ih y (by simp at hs; omega)) h
    | 4, S.nat _, _, h => exact nomatch (show none = some t from h)
    | 4, S.cons (S.cons _ _) _, _, h => exact nomatch (show none = some t from h)
    | 4, S.cons (S.nat _) (S.nat _), _, h => exact nomatch (show none = some t from h)
    | 4, S.cons (S.nat _) (S.cons _ (S.nat (_ + 1))), _, h => exact nomatch (show none = some t from h)
    | 4, S.cons (S.nat _) (S.cons _ (S.cons _ _)), _, h => exact nomatch (show none = some t from h)
    | 4, S.cons (S.nat m) (S.cons y (S.nat 0)), hs, h =>
      exact toF_exists (ih y (by simp at hs; omega)) h
    | _ + 5, _, _, h => exact nomatch (show none = some t from h)

/-- A number that decodes to a formula is the code of that formula. -/
theorem encode_of_decode {n : ℕ} {φ : ArithFormula}
    (h : (Encodable.decode n : Option ArithFormula) = some φ) : Encodable.encode φ = n := by
  have h1 : toF φ = S_equiv.symm n := toF_of _ _ (Nat.lt_succ_self _) φ h
  show S_equiv (toF φ) = n
  rw [h1, Equiv.apply_symm_apply]

#print axioms Bridge2.encode_of_decode

/-- If the codes of a sequence of named formulas are computable, then raw trees of the formulas can
be computed as well. -/
theorem exists_raw {f : ℕ → ArithFormula} {c : ℕ → ℕ} (hc : Computable c)
    (h : ∀ n, Encodable.decode (c n) = some (f n)) :
    ∃ x : ℕ → Formula, Computable x ∧ ∀ n, raw (x n) = f n := by
  classical
  have hcode : ∀ n, Encodable.encode (f n) = c n := fun n => encode_of_decode (h n)
  have hex : ∀ n, ∃ m, rawCode (Formula.dec m) = c n := fun n =>
    ⟨enc (rep (f n)), by rw [dec_enc, rawCode, raw_rep, hcode]⟩
  have hp : Computable₂ fun (n m : ℕ) => decide (rawCode (Formula.dec m) = c n) :=
    Primrec.eq.decide.to_comp.comp
      ((primrec_rawCode.comp primrec_dec).to_comp.comp Computable.snd) (hc.comp Computable.fst)
  have hfind : Computable fun n => Nat.find (hex n) := by
    refine (Partrec.rfind (p := fun (n m : ℕ) => Part.some (decide (rawCode (Formula.dec m) = c n)))
      hp.partrec.to₂).of_eq fun n => Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩)
    · rw [Part.mem_some_iff, eq_comm, decide_eq_true_iff]; exact Nat.find_spec (hex n)
    · rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]; exact Nat.find_min (hex n) hk
  refine ⟨fun n => Formula.dec (Nat.find (hex n)), primrec_dec.to_comp.comp hfind, fun n => ?_⟩
  apply Encodable.encode_injective
  rw [hcode]
  exact Nat.find_spec (hex n)

#print axioms Bridge2.exists_raw

end Bridge2
