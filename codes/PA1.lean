import Describability.Prop12H2

/-!
# General substitution (for PA derivations)

Hypothesis H4 (complete, consistent extensions of PA) needs a proof system. Its rules use
substitution of terms. Here we define a single general substitution: `φ.sb t₀ d k` at depth k
(under k bound variables)

* leaves the (bound) variables with index less than k unchanged,
* replaces the variable with index k by t₀ (shifted by k),
* replaces a variable with index i greater than k by the one with index `i - 1 + d`.

Special cases: φ[t/x₀] (`subst0`), shifting the free variables up by one (`shift`), and
x₀ ↦ S x₀ (`substS`). The semantics of substitution (`sat_sb`) and its primitive recursiveness
(`primrec_sb`) are proved here.
-/

namespace Describability

open Formula

namespace Term

/-- Shifting the variables by k. -/
def shiftT (k : ℕ) (t : Term) : Term := t.rename (· + k)

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_shiftT : Primrec₂ shiftT := by
  have hg : Primrec₂ fun (k : ℕ) (p : Term × List Term) => some (sel5 (tag p.1) zero
      (succ (p.2.getD 0 default)) (add (p.2.getD 0 default) (p.2.getD 1 default))
      (mul (p.2.getD 0 default) (p.2.getD 1 default)) (var (vidx p.1 + k))) := by
    have hL0 : Primrec fun p : ℕ × (Term × List Term) => p.2.2.getD 0 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : ℕ × (Term × List Term) => p.2.2.getD 1 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const zero) (primrec_succ.comp hL0) (primrec_add.comp hL0 hL1)
      (primrec_mul.comp hL0 hL1) (primrec_var.comp (Primrec.nat_add.comp
        (primrec_vidx.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)))).to₂
  exact primrec_rec _ hg (fun k t => by cases t <;> simp [children, shiftT, rename])

#print axioms Describability.Term.primrec_shiftT

/-- The variable case of substitution. -/
def sbVar (t₀ : Term) (d k i : ℕ) : Term :=
  bif decide (i < k) then var i else bif decide (i = k) then shiftT k t₀ else var (i - 1 + d)

/-- General substitution in a term. -/
def sb (t₀ : Term) (d k : ℕ) : Term → Term
  | zero => zero
  | succ t => succ (Term.sb t₀ d k t)
  | add a b => add (Term.sb t₀ d k a) (Term.sb t₀ d k b)
  | mul a b => mul (Term.sb t₀ d k a) (Term.sb t₀ d k b)
  | var i => sbVar t₀ d k i

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_sb : Primrec₂ fun (a : Term × ℕ × ℕ) (t : Term) => Term.sb a.1 a.2.1 a.2.2 t := by
  have hv : Primrec fun p : (Term × ℕ × ℕ) × ℕ => sbVar p.1.1 p.1.2.1 p.1.2.2 p.2 := by
    have hi : Primrec fun p : (Term × ℕ × ℕ) × ℕ => p.2 := Primrec.snd
    have hk : Primrec fun p : (Term × ℕ × ℕ) × ℕ => p.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hd : Primrec fun p : (Term × ℕ × ℕ) × ℕ => p.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    exact Primrec.cond (Primrec.nat_lt.decide.comp hi hk) (primrec_var.comp hi)
      (Primrec.cond (Primrec.eq.decide.comp hi hk)
        (primrec_shiftT.comp hk (Primrec.fst.comp Primrec.fst))
        (primrec_var.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp hi (Primrec.const 1)) hd)))
  have hg : Primrec₂ fun (a : Term × ℕ × ℕ) (p : Term × List Term) => some (sel5 (tag p.1) zero
      (succ (p.2.getD 0 default)) (add (p.2.getD 0 default) (p.2.getD 1 default))
      (mul (p.2.getD 0 default) (p.2.getD 1 default)) (sbVar a.1 a.2.1 a.2.2 (vidx p.1))) := by
    have hL0 : Primrec fun p : (Term × ℕ × ℕ) × (Term × List Term) => p.2.2.getD 0 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : (Term × ℕ × ℕ) × (Term × List Term) => p.2.2.getD 1 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const zero) (primrec_succ.comp hL0) (primrec_add.comp hL0 hL1)
      (primrec_mul.comp hL0 hL1) (hv.comp (Primrec.pair Primrec.fst
        (primrec_vidx.comp (Primrec.fst.comp Primrec.snd)))))).to₂
  exact primrec_rec _ hg (fun a t => by cases t <;> simp [children, sb])

#print axioms Describability.Term.primrec_sb

/-- Evaluation after substitution. -/
def sbEnv (t₀ : Term) (d k : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ := fun i =>
  if i < k then ρ i else if i = k then t₀.eval (fun j => ρ (j + k)) else ρ (i - 1 + d)

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem eval_sb (t₀ : Term) (d k : ℕ) (ρ : ℕ → ℕ) (t : Term) :
    (Term.sb t₀ d k t).eval ρ = t.eval (sbEnv t₀ d k ρ) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [sb, eval, ih]
  | add a b iha ihb => simp [sb, eval, iha, ihb]
  | mul a b iha ihb => simp [sb, eval, iha, ihb]
  | var i =>
    simp only [sb, sbVar, sbEnv, eval]
    by_cases h1 : i < k
    · simp [h1, eval]
    · by_cases h2 : i = k
      · simp [h2, shiftT, Function.comp_def]
      · simp [h1, h2, eval]

#print axioms Describability.Term.eval_sb

end Term

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sbEnv_succ (t₀ : Term) (d k a : ℕ) (ρ : ℕ → ℕ) :
    Term.sbEnv t₀ d (k + 1) (scons a ρ) = scons a (Term.sbEnv t₀ d k ρ) := by
  funext i
  cases i with
  | zero => simp [Term.sbEnv, scons]
  | succ i =>
    simp only [Term.sbEnv, scons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    by_cases h1 : i < k
    · simp [h1]
    · by_cases h2 : i = k
      · simp [h2]
      · simp only [h1, h2, ite_false]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [show i' + 1 + 1 - 1 + d = (i' + d) + 1 by omega, show i' + 1 - 1 + d = i' + d by omega]

#print axioms Describability.sbEnv_succ

namespace Formula

/-- General substitution in a formula (k increases under ∃). -/
def sb (t₀ : Term) (d : ℕ) : ℕ → Formula → Formula
  | k, eq a b => eq (Term.sb t₀ d k a) (Term.sb t₀ d k b)
  | k, lt a b => lt (Term.sb t₀ d k a) (Term.sb t₀ d k b)
  | k, neg φ => neg (sb t₀ d k φ)
  | k, and φ ψ => and (sb t₀ d k φ) (sb t₀ d k ψ)
  | k, ex φ => ex (sb t₀ d (k + 1) φ)

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sat_sb (t₀ : Term) (d k : ℕ) (ρ : ℕ → ℕ) (φ : Formula) :
    Sat ρ (Formula.sb t₀ d k φ) ↔ Sat (Term.sbEnv t₀ d k ρ) φ := by
  induction φ generalizing k ρ with
  | eq a b => simp [sb, Sat, Term.eval_sb]
  | lt a b => simp [sb, Sat, Term.eval_sb]
  | neg φ ih => simp [sb, Sat, ih]
  | and φ ψ ihφ ihψ => simp [sb, Sat, ihφ, ihψ]
  | ex φ ih => simp [sb, Sat, ih, sbEnv_succ]

#print axioms Describability.Formula.sat_sb

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_sb : Primrec₂ fun (a : Term × ℕ) (p : Formula × ℕ) => Formula.sb a.1 a.2 p.2 p.1 := by
  have hg : Primrec₂ fun (a : Term × ℕ) (q : (Formula × ℕ) × List Formula) => some (sel5
      (tag q.1.1)
      (eq (Term.sb a.1 a.2 q.1.2 q.1.1.tL) (Term.sb a.1 a.2 q.1.2 q.1.1.tR))
      (lt (Term.sb a.1 a.2 q.1.2 q.1.1.tL) (Term.sb a.1 a.2 q.1.2 q.1.1.tR))
      (neg (q.2.getD 0 default)) (and (q.2.getD 0 default) (q.2.getD 1 default))
      (ex (q.2.getD 0 default))) := by
    have hφ : Primrec fun q : (Term × ℕ) × ((Formula × ℕ) × List Formula) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hk : Primrec fun q : (Term × ℕ) × ((Formula × ℕ) × List Formula) => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hL0 : Primrec fun q : (Term × ℕ) × ((Formula × ℕ) × List Formula) =>
        q.2.2.getD 0 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun q : (Term × ℕ) × ((Formula × ℕ) × List Formula) =>
        q.2.2.getD 1 default :=
      (Primrec.list_getD default).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have ha : Primrec fun q : (Term × ℕ) × ((Formula × ℕ) × List Formula) =>
        (q.1.1, q.1.2, q.2.1.2) :=
      Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) hk)
    have hiL := Term.primrec_sb.comp ha (primrec_tL.comp hφ)
    have hiR := Term.primrec_sb.comp ha (primrec_tR.comp hφ)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ)
      (primrec_eq.comp hiL hiR) (primrec_lt.comp hiL hiR) (primrec_neg.comp hL0)
      (primrec_and.comp hL0 hL1) (primrec_ex.comp hL0))).to₂
  exact primrec_recK _ hg (fun a p => by
    obtain ⟨φ, k⟩ := p
    cases φ <;> simp [childrenK, sb])

#print axioms Describability.Formula.primrec_sb

/-! ### Special cases -/

/-- φ[t/x₀]: t in place of the free variable with index 0, the others moved down by one. -/
def subst0 (t : Term) (φ : Formula) : Formula := Formula.sb t 0 0 φ

/-- Shifting the free variables up by one (makes room for a new bound variable). -/
def shift (φ : Formula) : Formula := Formula.sb (.var 1) 2 0 φ

/-- x₀ ↦ S x₀, the other variables stay. -/
def substS (φ : Formula) : Formula := Formula.sb (.succ (.var 0)) 1 0 φ

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sat_subst0 (t : Term) (φ : Formula) (ρ : ℕ → ℕ) :
    Sat ρ (subst0 t φ) ↔ Sat (scons (t.eval ρ) ρ) φ := by
  rw [subst0, sat_sb]
  have : Term.sbEnv t 0 0 ρ = scons (t.eval ρ) ρ := by
    funext i; cases i <;> simp [Term.sbEnv, scons]
  rw [this]

#print axioms Describability.Formula.sat_subst0

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sat_shift (φ : Formula) (ρ : ℕ → ℕ) : Sat ρ (shift φ) ↔ Sat (fun i => ρ (i + 1)) φ := by
  rw [shift, sat_sb]
  have : Term.sbEnv (.var 1) 2 0 ρ = fun i => ρ (i + 1) := by
    funext i; cases i <;> simp [Term.sbEnv, Term.eval]
  rw [this]

#print axioms Describability.Formula.sat_shift

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sat_shift_scons (φ : Formula) (a : ℕ) (ρ : ℕ → ℕ) :
    Sat (scons a ρ) (shift φ) ↔ Sat ρ φ := by
  rw [sat_shift]; rfl

#print axioms Describability.Formula.sat_shift_scons

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sat_substS (φ : Formula) (ρ : ℕ → ℕ) :
    Sat ρ (substS φ) ↔ Sat (scons (ρ 0 + 1) (fun i => ρ (i + 1))) φ := by
  rw [substS, sat_sb]
  have : Term.sbEnv (.succ (.var 0)) 1 0 ρ = scons (ρ 0 + 1) (fun i => ρ (i + 1)) := by
    funext i; cases i <;> simp [Term.sbEnv, Term.eval, scons]
  rw [this]

#print axioms Describability.Formula.sat_substS

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_subst0 : Primrec₂ subst0 :=
  (primrec_sb.comp (Primrec.pair Primrec.fst (Primrec.const 0))
    (Primrec.pair Primrec.snd (Primrec.const 0))).of_eq fun _ => rfl

#print axioms Describability.Formula.primrec_subst0

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_shift : Primrec shift :=
  (primrec_sb.comp (Primrec.const (Term.var 1, 2)) (Primrec.pair Primrec.id (Primrec.const 0))).of_eq
    fun _ => rfl

#print axioms Describability.Formula.primrec_shift

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_substS : Primrec substS :=
  (primrec_sb.comp (Primrec.const (Term.succ (Term.var 0), 1))
    (Primrec.pair Primrec.id (Primrec.const 0))).of_eq fun _ => rfl

#print axioms Describability.Formula.primrec_substS

end Formula

end Describability
