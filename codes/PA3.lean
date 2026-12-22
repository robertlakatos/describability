import Describability.PA2

/-!
# Derived rules in PA and Σ₁-completeness

The Rosser argument (H4: "excludes every machine") needs PA to decide the bounded (Δ₀)
sentences: it proves the true ones, and proves the negation of the false ones (`delta0_complete`).
For this we build up here the necessary derived rules: propositional logic, equality,
axiom instances, evaluation of closed terms, comparison of numerals, bounded
quantifiers.
-/

namespace Describability

open Formula

/-! ## Syntactic auxiliary lemmas -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.shiftT_zero (t : Term) : Term.shiftT 0 t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Term.shiftT] at ih ⊢; simp only [Term.rename, ih]
  | add a b iha ihb => simp only [Term.shiftT] at iha ihb ⊢; simp only [Term.rename, iha, ihb]
  | mul a b iha ihb => simp only [Term.shiftT] at iha ihb ⊢; simp only [Term.rename, iha, ihb]
  | var i => rfl

#print axioms Describability.Term.shiftT_zero

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.sb_shift1 (t₀ s : Term) : Term.sb t₀ 0 0 (Term.shiftT 1 s) = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [Term.shiftT, Term.rename] at ih ⊢; simp [Term.sb, ih]
  | add a b iha ihb => simp only [Term.shiftT, Term.rename] at iha ihb ⊢; simp [Term.sb, iha, ihb]
  | mul a b iha ihb => simp only [Term.shiftT, Term.rename] at iha ihb ⊢; simp [Term.sb, iha, ihb]
  | var i => simp [Term.shiftT, Term.rename, Term.sb, Term.sbVar]

#print axioms Describability.Term.sb_shift1

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.sb_closed {t₀ : Term} {d k : ℕ} {t : Term} (h : t.ClosedBelow k) :
    Term.sb t₀ d k t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Term.sb, ih h]
  | add a b iha ihb => simp [Term.sb, iha h.1, ihb h.2]
  | mul a b iha ihb => simp [Term.sb, iha h.1, ihb h.2]
  | var i => simp only [Term.ClosedBelow] at h; simp [Term.sb, Term.sbVar, h]

#print axioms Describability.Term.sb_closed

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Formula.sb_closed {t₀ : Term} {d : ℕ} {φ : Formula} {k : ℕ} (h : φ.ClosedBelow k) :
    Formula.sb t₀ d k φ = φ := by
  induction φ generalizing k with
  | eq a b => simp [Formula.sb, Term.sb_closed h.1, Term.sb_closed h.2]
  | lt a b => simp [Formula.sb, Term.sb_closed h.1, Term.sb_closed h.2]
  | neg φ ih => simp [Formula.sb, ih h]
  | and φ ψ ihφ ihψ => simp [Formula.sb, ihφ h.1, ihψ h.2]
  | ex φ ih => simp [Formula.sb, ih (k := k + 1) h]

#print axioms Describability.Formula.sb_closed

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.shiftT_numeral (k m : ℕ) : Term.shiftT k (Term.numeral m) = Term.numeral m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Term.shiftT, Term.rename, Term.numeral] at ih ⊢; rw [ih]

#print axioms Describability.Term.shiftT_numeral

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.inst_eq_sb (k m : ℕ) (t : Term) : t.inst k m = Term.sb (Term.numeral m) 0 k t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Term.inst, Term.sb, ih]
  | add a b iha ihb => simp [Term.inst, Term.sb, iha, ihb]
  | mul a b iha ihb => simp [Term.inst, Term.sb, iha, ihb]
  | var i =>
    simp only [Term.inst, Term.sb, Term.sbVar, Term.shiftT_numeral]
    by_cases h1 : i < k
    · simp [h1]
    · by_cases h2 : i = k <;> simp [h1, h2]

#print axioms Describability.Term.inst_eq_sb

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Formula.inst_eq_sb (k m : ℕ) (φ : Formula) : φ.inst k m = Formula.sb (Term.numeral m) 0 k φ := by
  induction φ generalizing k with
  | eq a b => simp [Formula.inst, Formula.sb, Term.inst_eq_sb]
  | lt a b => simp [Formula.inst, Formula.sb, Term.inst_eq_sb]
  | neg φ ih => simp [Formula.inst, Formula.sb, ih]
  | and φ ψ ihφ ihψ => simp [Formula.inst, Formula.sb, ihφ, ihψ]
  | ex φ ih => simp [Formula.inst, Formula.sb, ih]

#print axioms Describability.Formula.inst_eq_sb

/-- φ(m̄) = φ[m̄/x₀]. -/
theorem inst0_eq_subst0 (m : ℕ) (φ : Formula) : φ.inst 0 m = subst0 (Term.numeral m) φ :=
  Formula.inst_eq_sb 0 m φ

#print axioms Describability.inst0_eq_subst0

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem subst0_neg (t : Term) (φ : Formula) : subst0 t (neg φ) = neg (subst0 t φ) := rfl

#print axioms Describability.subst0_neg
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem subst0_and (t : Term) (φ ψ : Formula) :
    subst0 t (and φ ψ) = and (subst0 t φ) (subst0 t ψ) := rfl

#print axioms Describability.subst0_and
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem subst0_eq (t a b : Term) :
    subst0 t (eq a b) = eq (Term.sb t 0 0 a) (Term.sb t 0 0 b) := rfl

#print axioms Describability.subst0_eq
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem subst0_lt (t a b : Term) :
    subst0 t (lt a b) = lt (Term.sb t 0 0 a) (Term.sb t 0 0 b) := rfl

#print axioms Describability.subst0_lt
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb00_var0 (t : Term) : Term.sb t 0 0 (.var 0) = t := by
  simp [Term.sb, Term.sbVar, Term.shiftT_zero]

#print axioms Describability.sb00_var0
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb00_var_succ (t : Term) (i : ℕ) : Term.sb t 0 0 (.var (i + 1)) = .var i := by
  simp [Term.sb, Term.sbVar]

#print axioms Describability.sb00_var_succ
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb00_shift1 (t s : Term) : Term.sb t 0 0 (Term.shiftT 1 s) = s := Term.sb_shift1 t s

#print axioms Describability.sb00_shift1
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb00_numeral (t : Term) (m : ℕ) : Term.sb t 0 0 (Term.numeral m) = Term.numeral m :=
  Term.sb_closed (Term.closedBelow_numeral 0 m)

#print axioms Describability.sb00_numeral
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb_succ (t : Term) (d k : ℕ) (a : Term) :
    Term.sb t d k (.succ a) = .succ (Term.sb t d k a) := rfl

#print axioms Describability.sb_succ
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb_add (t : Term) (d k : ℕ) (a b : Term) :
    Term.sb t d k (.add a b) = .add (Term.sb t d k a) (Term.sb t d k b) := rfl

#print axioms Describability.sb_add
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb_mul (t : Term) (d k : ℕ) (a b : Term) :
    Term.sb t d k (.mul a b) = .mul (Term.sb t d k a) (Term.sb t d k b) := rfl

#print axioms Describability.sb_mul
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb_zero (t : Term) (d k : ℕ) : Term.sb t d k .zero = .zero := rfl

#print axioms Describability.sb_zero

/-! ## Propositional logic -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_em (ψ : Formula) (Δ : List Formula) : Prov (neg ψ :: ψ :: Δ) :=
  prov_wk (prov_ax (φ := ψ) (Δ := neg ψ :: Δ) (by simp)) (by simp; tauto)

#print axioms Describability.prov_em

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_em' (ψ : Formula) (Δ : List Formula) : Prov (ψ :: neg ψ :: Δ) :=
  prov_ax (by simp)

#print axioms Describability.prov_em'

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_mono {Γ Δ : List Formula} (h : Prov Γ) (hs : Γ ⊆ Δ) : Prov Δ := prov_wk h hs

#print axioms Describability.prov_mono

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_cons {Γ : List Formula} (φ : Formula) (h : Prov Γ) : Prov (φ :: Γ) :=
  prov_wk h (fun _ hx => List.mem_cons_of_mem _ hx)

#print axioms Describability.prov_cons

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_swap {a b : Formula} {Δ : List Formula} (h : Prov (a :: b :: Δ)) : Prov (b :: a :: Δ) :=
  prov_wk h (by intro x hx; simp at hx ⊢; tauto)

#print axioms Describability.prov_swap

/-- Modus ponens in sequent form. -/
theorem prov_mp {φ ψ : Formula} {Δ : List Formula} (h1 : Prov (φ :: Δ)) (h2 : Prov (neg φ :: ψ :: Δ)) :
    Prov (ψ :: Δ) :=
  prov_cut φ (prov_mono h1 (by intro x hx; simp at hx ⊢; tauto)) (prov_mono h2 (by
    intro x hx; simp at hx ⊢; tauto))

#print axioms Describability.prov_mp

/-- Introduction of φ ∨ ψ. -/
theorem prov_or_intro {φ ψ : Formula} {Δ : List Formula} (h : Prov (φ :: ψ :: Δ)) :
    Prov (Formula.or φ ψ :: Δ) :=
  prov_nand (prov_nn (prov_swap (prov_nn (prov_swap h))))

#print axioms Describability.prov_or_intro

/-- Case analysis: if φ ∨ ψ, and Δ follows both from φ and from ψ. -/
theorem prov_or_elim {φ ψ : Formula} {Δ : List Formula} (h : Prov (Formula.or φ ψ :: Δ))
    (h1 : Prov (neg φ :: Δ)) (h2 : Prov (neg ψ :: Δ)) : Prov Δ :=
  prov_cut (and (neg φ) (neg ψ)) (prov_and h1 h2) h

#print axioms Describability.prov_or_elim

/-- Applying an implication. -/
theorem prov_imp_elim {φ ψ : Formula} {Δ : List Formula} (h : Prov (imp φ ψ :: Δ))
    (h1 : Prov (φ :: Δ)) : Prov (ψ :: Δ) := by
  refine prov_or_elim (φ := neg φ) (ψ := ψ) (prov_cons ψ h |> fun h' => prov_swap h') ?_ ?_
  · exact prov_mono (prov_nn h1) (by intro x hx; simp at hx ⊢; tauto)
  · exact prov_em ψ Δ

#print axioms Describability.prov_imp_elim

/-- ∀-elimination. -/
theorem prov_inst_all {φ : Formula} {Δ : List Formula} (h : Prov (all φ :: Δ)) (t : Term) :
    Prov (subst0 t φ :: Δ) := by
  refine prov_cut (all φ) (prov_mono h (by intro x hx; simp at hx ⊢; tauto)) ?_
  exact prov_nn (prov_ex t (by simpa using prov_em (subst0 t φ) Δ))

#print axioms Describability.prov_inst_all

/-! ## Instances of the PA axioms -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_baseAx {A : Formula} (h : A ∈ baseAx) (Δ : List Formula) : Prov (A :: Δ) :=
  prov_axm h

#print axioms Describability.prov_baseAx

/-- Instance of a two-variable axiom: x := s, y := t. -/
theorem prov_inst2 {B : Formula} {Δ : List Formula} (h : Prov (all (all B) :: Δ)) (s t : Term) :
    Prov (subst0 t (Formula.sb s 0 1 B) :: Δ) :=
  prov_inst_all (prov_inst_all h s) t

#print axioms Describability.prov_inst2

section Inst
open Term

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb01_var0 (s : Term) : Term.sb s 0 1 (.var 0) = .var 0 := by
  simp [Term.sb, Term.sbVar]

#print axioms Describability.sb01_var0
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sb01_var1 (s : Term) : Term.sb s 0 1 (.var 1) = Term.shiftT 1 s := by
  simp [Term.sb, Term.sbVar]

#print axioms Describability.sb01_var1

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_Q1 (t : Term) (Δ : List Formula) : Prov (neg (eq (succ t) zero) :: Δ) := by
  have := prov_inst_all (prov_baseAx (A := all (neg (.eq (succ (.var 0)) zero))) (by simp [baseAx]) Δ) t
  simpa using this

#print axioms Describability.ax_Q1

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_Q2 (s t : Term) (Δ : List Formula) :
    Prov (imp (eq (succ s) (succ t)) (eq s t) :: Δ) := by
  have := prov_inst2 (prov_baseAx (A := all (all (imp (.eq (succ (.var 1)) (succ (.var 0)))
    (.eq (.var 1) (.var 0))))) (by simp [baseAx]) Δ) s t
  simpa [imp, Formula.or, Formula.sb] using this

#print axioms Describability.ax_Q2

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_Q3 (t : Term) (Δ : List Formula) : Prov (eq (add t zero) t :: Δ) := by
  have := prov_inst_all (prov_baseAx (A := all (.eq (add (.var 0) zero) (.var 0))) (by simp [baseAx]) Δ) t
  simpa using this

#print axioms Describability.ax_Q3

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_Q4 (s t : Term) (Δ : List Formula) :
    Prov (eq (add s (succ t)) (succ (add s t)) :: Δ) := by
  have := prov_inst2 (prov_baseAx (A := all (all (.eq (add (.var 1) (succ (.var 0)))
    (succ (add (.var 1) (.var 0)))))) (by simp [baseAx]) Δ) s t
  simpa [Formula.sb] using this

#print axioms Describability.ax_Q4

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_Q5 (t : Term) (Δ : List Formula) : Prov (eq (mul t zero) zero :: Δ) := by
  have := prov_inst_all (prov_baseAx (A := all (.eq (mul (.var 0) zero) zero)) (by simp [baseAx]) Δ) t
  simpa using this

#print axioms Describability.ax_Q5

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_Q6 (s t : Term) (Δ : List Formula) :
    Prov (eq (mul s (succ t)) (add (mul s t) s) :: Δ) := by
  have := prov_inst2 (prov_baseAx (A := all (all (.eq (mul (.var 1) (succ (.var 0)))
    (add (mul (.var 1) (.var 0)) (.var 1))))) (by simp [baseAx]) Δ) s t
  simpa [Formula.sb] using this

#print axioms Describability.ax_Q6

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_L1 (t : Term) (Δ : List Formula) : Prov (neg (lt t zero) :: Δ) := by
  have := prov_inst_all (prov_baseAx (A := all (neg (.lt (.var 0) zero))) (by simp [baseAx]) Δ) t
  simpa using this

#print axioms Describability.ax_L1

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_L2a (s t : Term) (Δ : List Formula) :
    Prov (imp (lt s (succ t)) (Formula.or (lt s t) (eq s t)) :: Δ) := by
  have := prov_inst2 (prov_baseAx (A := all (all (imp (.lt (.var 1) (succ (.var 0)))
    (Formula.or (.lt (.var 1) (.var 0)) (.eq (.var 1) (.var 0)))))) (by simp [baseAx]) Δ) s t
  simpa [imp, Formula.or, Formula.sb] using this

#print axioms Describability.ax_L2a

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_L2b (s t : Term) (Δ : List Formula) :
    Prov (imp (Formula.or (lt s t) (eq s t)) (lt s (succ t)) :: Δ) := by
  have := prov_inst2 (prov_baseAx (A := all (all (imp (Formula.or (.lt (.var 1) (.var 0))
    (.eq (.var 1) (.var 0))) (.lt (.var 1) (succ (.var 0)))))) (by simp [baseAx]) Δ) s t
  simpa [imp, Formula.or, Formula.sb] using this

#print axioms Describability.ax_L2b

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem ax_L3 (s t : Term) (Δ : List Formula) :
    Prov (Formula.or (lt s t) (Formula.or (eq s t) (lt t s)) :: Δ) := by
  have := prov_inst2 (prov_baseAx (A := all (all (Formula.or (.lt (.var 1) (.var 0))
    (Formula.or (.eq (.var 1) (.var 0)) (.lt (.var 0) (.var 1)))))) (by simp [baseAx]) Δ) s t
  simpa [Formula.or, Formula.sb] using this

#print axioms Describability.ax_L3

end Inst

/-! ## Equality -/

/-- Automatic closing of subset goals. -/
local macro "subs" : term =>
  `(by intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hx ⊢; tauto)

/-- Rewriting: a = b and φ(a) ⊢ φ(b). -/
theorem prov_rw (φ : Formula) {a b : Term} {Δ : List Formula} (hab : Prov (eq a b :: Δ))
    (ha : Prov (subst0 a φ :: Δ)) : Prov (subst0 b φ :: Δ) := by
  have hL : Prov (neg (eq a b) :: neg (subst0 a φ) :: subst0 b φ :: Δ) :=
    prov_leib φ (by simp) (by simp)
  refine prov_cut (eq a b) (prov_mono hab subs) ?_
  exact prov_cut (subst0 a φ) (prov_mono ha subs) (prov_mono hL subs)

#print axioms Describability.prov_rw

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_eq_symm {a b : Term} {Δ : List Formula} (h : Prov (eq a b :: Δ)) : Prov (eq b a :: Δ) := by
  have := prov_rw (eq (.var 0) (Term.shiftT 1 a)) h (by simpa using prov_refl)
  simpa using this

#print axioms Describability.prov_eq_symm

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_eq_trans {a b c : Term} {Δ : List Formula} (h1 : Prov (eq a b :: Δ))
    (h2 : Prov (eq b c :: Δ)) : Prov (eq a c :: Δ) := by
  have := prov_rw (eq (Term.shiftT 1 a) (.var 0)) h2 (by simpa using h1)
  simpa using this

#print axioms Describability.prov_eq_trans

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_congr_succ {a b : Term} {Δ : List Formula} (h : Prov (eq a b :: Δ)) :
    Prov (eq (.succ a) (.succ b) :: Δ) := by
  have := prov_rw (eq (.succ (Term.shiftT 1 a)) (.succ (.var 0))) h (by simpa using prov_refl)
  simpa using this

#print axioms Describability.prov_congr_succ

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_congr_add {a a' b b' : Term} {Δ : List Formula} (ha : Prov (eq a a' :: Δ))
    (hb : Prov (eq b b' :: Δ)) : Prov (eq (.add a b) (.add a' b') :: Δ) := by
  have h1 := prov_rw (eq (.add (Term.shiftT 1 a) (Term.shiftT 1 b)) (.add (.var 0) (Term.shiftT 1 b)))
    ha (by simpa using prov_refl)
  have h2 := prov_rw (eq (.add (Term.shiftT 1 a) (Term.shiftT 1 b)) (.add (Term.shiftT 1 a') (.var 0)))
    hb (by simpa using h1)
  simpa using h2

#print axioms Describability.prov_congr_add

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_congr_mul {a a' b b' : Term} {Δ : List Formula} (ha : Prov (eq a a' :: Δ))
    (hb : Prov (eq b b' :: Δ)) : Prov (eq (.mul a b) (.mul a' b') :: Δ) := by
  have h1 := prov_rw (eq (.mul (Term.shiftT 1 a) (Term.shiftT 1 b)) (.mul (.var 0) (Term.shiftT 1 b)))
    ha (by simpa using prov_refl)
  have h2 := prov_rw (eq (.mul (Term.shiftT 1 a) (Term.shiftT 1 b)) (.mul (Term.shiftT 1 a') (.var 0)))
    hb (by simpa using h1)
  simpa using h2

#print axioms Describability.prov_congr_mul

/-- If a = a', b = b' and a' < b', then a < b. -/
theorem prov_lt_of {a a' b b' : Term} {Δ : List Formula} (ha : Prov (eq a a' :: Δ))
    (hb : Prov (eq b b' :: Δ)) (h : Prov (lt a' b' :: Δ)) : Prov (lt a b :: Δ) := by
  have h1 := prov_rw (lt (.var 0) (Term.shiftT 1 b')) (prov_eq_symm ha) (by simpa using h)
  have h2 := prov_rw (lt (Term.shiftT 1 a) (.var 0)) (prov_eq_symm hb) (by simpa using h1)
  simpa using h2

#print axioms Describability.prov_lt_of

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_nlt_of {a a' b b' : Term} {Δ : List Formula} (ha : Prov (eq a a' :: Δ))
    (hb : Prov (eq b b' :: Δ)) (h : Prov (neg (lt a' b') :: Δ)) : Prov (neg (lt a b) :: Δ) := by
  have h1 := prov_rw (neg (lt (.var 0) (Term.shiftT 1 b'))) (prov_eq_symm ha) (by simpa using h)
  have h2 := prov_rw (neg (lt (Term.shiftT 1 a) (.var 0))) (prov_eq_symm hb) (by simpa using h1)
  simpa using h2

#print axioms Describability.prov_nlt_of

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_eq_of {a a' b b' : Term} {Δ : List Formula} (ha : Prov (eq a a' :: Δ))
    (hb : Prov (eq b b' :: Δ)) (h : Prov (eq a' b' :: Δ)) : Prov (eq a b :: Δ) :=
  prov_eq_trans (prov_eq_trans ha h) (prov_eq_symm hb)

#print axioms Describability.prov_eq_of

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_neq_of {a a' b b' : Term} {Δ : List Formula} (ha : Prov (eq a a' :: Δ))
    (hb : Prov (eq b b' :: Δ)) (h : Prov (neg (eq a' b') :: Δ)) : Prov (neg (eq a b) :: Δ) := by
  have h1 := prov_rw (neg (eq (.var 0) (Term.shiftT 1 b'))) (prov_eq_symm ha) (by simpa using h)
  have h2 := prov_rw (neg (eq (Term.shiftT 1 a) (.var 0))) (prov_eq_symm hb) (by simpa using h1)
  simpa using h2

#print axioms Describability.prov_neq_of

/-! ## Numerals -/

local notation "num" => Term.numeral

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem num_succ (n : ℕ) : num (n + 1) = .succ (num n) := rfl

#print axioms Describability.num_succ

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_num_add (n m : ℕ) (Δ : List Formula) : Prov (eq (.add (num n) (num m)) (num (n + m)) :: Δ) := by
  induction m with
  | zero => exact ax_Q3 _ Δ
  | succ m ih =>
    rw [num_succ, show n + (m + 1) = (n + m) + 1 by omega, num_succ]
    exact prov_eq_trans (ax_Q4 _ _ Δ) (prov_congr_succ ih)

#print axioms Describability.prov_num_add

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_num_mul (n m : ℕ) (Δ : List Formula) : Prov (eq (.mul (num n) (num m)) (num (n * m)) :: Δ) := by
  induction m with
  | zero => exact ax_Q5 _ Δ
  | succ m ih =>
    rw [num_succ, Nat.mul_succ]
    exact prov_eq_trans (ax_Q6 _ _ Δ) (prov_eq_trans (prov_congr_add ih prov_refl) (prov_num_add _ _ Δ))

#print axioms Describability.prov_num_mul

/-- The value of a closed term is computable in PA: t = ⟦t⟧‾. -/
theorem prov_eval {t : Term} (ht : t.ClosedBelow 0) (Δ : List Formula) :
    Prov (eq t (num (t.eval ρ₀)) :: Δ) := by
  induction t with
  | zero => exact prov_refl
  | succ t ih => exact prov_congr_succ (ih ht)
  | add a b iha ihb =>
    exact prov_eq_trans (prov_congr_add (iha ht.1) (ihb ht.2)) (prov_num_add _ _ Δ)
  | mul a b iha ihb =>
    exact prov_eq_trans (prov_congr_mul (iha ht.1) (ihb ht.2)) (prov_num_mul _ _ Δ)
  | var i => exact absurd ht (by simp [Term.ClosedBelow])

#print axioms Describability.prov_eval

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_neq_symm {a b : Term} {Δ : List Formula} (h : Prov (neg (eq a b) :: Δ)) :
    Prov (neg (eq b a) :: Δ) :=
  prov_cut (eq a b) (prov_eq_symm (prov_em' (eq b a) Δ) |> fun h' => prov_mono h' subs)
    (prov_mono h subs)

#print axioms Describability.prov_neq_symm

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_num_ne : ∀ {n m : ℕ}, n ≠ m → ∀ Δ, Prov (neg (eq (num n) (num m)) :: Δ)
  | 0, 0, h, _ => absurd rfl h
  | 0, m + 1, _, Δ => prov_neq_symm (ax_Q1 _ Δ)
  | n + 1, 0, _, Δ => ax_Q1 _ Δ
  | n + 1, m + 1, h, Δ => by
    have ih := prov_num_ne (n := n) (m := m) (by omega) (neg (eq (num (n + 1)) (num (m + 1))) :: Δ)
    refine prov_cut (eq (num n) (num m)) ?_ ih
    exact prov_imp_elim (ax_Q2 _ _ _) (prov_em' _ _)

#print axioms Describability.prov_num_ne

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_num_lt : ∀ {n m : ℕ}, n < m → ∀ Δ, Prov (lt (num n) (num m) :: Δ)
  | _, 0, h, _ => absurd h (by omega)
  | n, m + 1, h, Δ => by
    refine prov_imp_elim (ax_L2b _ _ Δ) (prov_or_intro ?_)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h' | rfl
    · exact prov_mono (prov_num_lt h' Δ) subs
    · exact prov_mono (prov_refl (t := num n) (Δ := Δ)) subs

#print axioms Describability.prov_num_lt

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_num_nlt : ∀ {n m : ℕ}, ¬ n < m → ∀ Δ, Prov (neg (lt (num n) (num m)) :: Δ)
  | n, 0, _, Δ => ax_L1 _ Δ
  | n, m + 1, h, Δ => by
    set Γ := neg (lt (num n) (num (m + 1))) :: Δ
    refine prov_cut (Formula.or (lt (num n) (num m)) (eq (num n) (num m))) ?_ ?_
    · exact prov_imp_elim (ax_L2a _ _ Γ) (prov_em' _ _)
    · refine prov_nn (prov_and ?_ ?_)
      · exact prov_num_nlt (by omega) Γ
      · exact prov_num_ne (by omega) Γ

#print axioms Describability.prov_num_nlt

/-! ## Bounded quantifier -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_cases : ∀ (L : List Formula) {Δ : List Formula}, Prov (L ++ Δ) →
    (∀ ψ ∈ L, Prov (neg ψ :: Δ)) → Prov Δ
  | [], _, h, _ => h
  | ψ :: L, Δ, h, hL => by
    refine prov_cases L ?_ (fun χ hχ => hL χ (by simp [hχ]))
    exact prov_cut ψ (by simpa using h) (prov_mono (hL ψ (by simp)) subs)

#print axioms Describability.prov_cases

/-- x₀ < n̄ ⊢ x₀ = 0̄ ∨ … ∨ x₀ = (n-1)‾. -/
theorem prov_bnd_or (n : ℕ) :
    Prov (neg (lt (.var 0) (num n)) :: (List.range n).map fun k => eq (.var 0) (num k)) := by
  induction n with
  | zero => exact ax_L1 _ _
  | succ n ih =>
    rw [List.range_succ, List.map_append, num_succ]
    set Γ := neg (lt (.var 0) (.succ (num n))) ::
      ((List.range n).map fun k => eq (.var 0) (num k)) ++ [eq (.var 0) (num n)]
    have hor : Prov (Formula.or (lt (.var 0) (num n)) (eq (.var 0) (num n)) :: Γ) :=
      prov_imp_elim (ax_L2a _ _ Γ) (prov_ax (by simp [Γ]))
    refine prov_or_elim hor (prov_mono ih ?_) (prov_mono (prov_em (eq (.var 0) (num n)) []) ?_)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · subst h
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))

#print axioms Describability.prov_bnd_or

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.sb_var_self {k : ℕ} {t : Term} (ht : t.ClosedBelow (k + 1)) :
    Term.sb (.var 0) 0 k t = t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [ih ht]
    | add a b iha ihb => simp [iha ht.1, ihb ht.2]
    | mul a b iha ihb => simp [iha ht.1, ihb ht.2]
    | var i =>
      simp only [Term.ClosedBelow] at ht
      simp only [Term.sb, Term.sbVar]
      by_cases h1 : i < k
      · simp [h1]
      · have : i = k := by omega
        subst this; simp [Term.shiftT, Term.rename]

#print axioms Describability.Term.sb_var_self

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Formula.sb_var_self {φ : Formula} {k : ℕ} (h : φ.ClosedBelow (k + 1)) :
    Formula.sb (.var 0) 0 k φ = φ := by
  induction φ generalizing k with
  | eq a b => simp [Formula.sb, Term.sb_var_self h.1, Term.sb_var_self h.2]
  | lt a b => simp [Formula.sb, Term.sb_var_self h.1, Term.sb_var_self h.2]
  | neg φ ih => simp [Formula.sb, ih h]
  | and φ ψ ihφ ihψ => simp [Formula.sb, ihφ h.1, ihψ h.2]
  | ex φ ih => simp [Formula.sb, ih (k := k + 1) h]

#print axioms Describability.Formula.sb_var_self

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem subst0_var0 {φ : Formula} (h : φ.ClosedBelow 1) : subst0 (.var 0) φ = φ :=
  Formula.sb_var_self (k := 0) h

#print axioms Describability.subst0_var0

/-- Bounded ∀: if φ(k̄) is false for every k < n, then ⊢ ¬(x₀ < n̄) ∨ ¬φ(x₀). -/
theorem prov_ball {φ : Formula} (hφ : φ.ClosedBelow 1) (n : ℕ) (Δ : List Formula)
    (h : ∀ k < n, Prov (neg (subst0 (num k) φ) :: Δ)) :
    Prov (neg (lt (.var 0) (num n)) :: neg φ :: Δ) := by
  refine prov_cases ((List.range n).map fun k => eq (.var 0) (num k)) (prov_mono (prov_bnd_or n) ?_) ?_
  · intro x hx; simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto
  · intro ψ hψ
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hψ
    rw [List.mem_range] at hk
    have hL : Prov (neg (eq (.var 0) (num k)) :: neg φ :: subst0 (num k) φ ::
        neg (lt (.var 0) (num n)) :: Δ) :=
      prov_leib φ (by simp [subst0_var0 hφ]) (by simp)
    exact prov_cut (subst0 (num k) φ) (prov_mono hL subs) (prov_mono (h k hk) subs)

#print axioms Describability.prov_ball

/-! ## Δ₀-completeness -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.closedBelow0_of_fresh0 {t : Term} (h1 : t.ClosedBelow 1) (h0 : t.Fresh0) :
    t.ClosedBelow 0 := by
  induction t with
  | zero => trivial
  | succ t ih => exact ih h1 h0
  | add a b iha ihb => exact ⟨iha h1.1 h0.1, ihb h1.2 h0.2⟩
  | mul a b iha ihb => exact ⟨iha h1.1 h0.1, ihb h1.2 h0.2⟩
  | var i => simp only [Term.ClosedBelow, Term.Fresh0] at h1 h0 ⊢; omega

#print axioms Describability.Term.closedBelow0_of_fresh0

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem Term.eval_closed0 {t : Term} (h : t.ClosedBelow 0) (ρ ρ' : ℕ → ℕ) : t.eval ρ = t.eval ρ' := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb => simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb => simp [Term.eval, iha h.1, ihb h.2]
  | var i => exact absurd h (by simp [Term.ClosedBelow])

#print axioms Describability.Term.eval_closed0

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem sat_inst0 (φ : Formula) (k : ℕ) : Sat ρ₀ (φ.inst 0 k) ↔ Sat (scons k ρ₀) φ := by
  rw [Formula.sat_inst, insertAt_zero]

#print axioms Describability.sat_inst0

/-- PA decides the bounded sentences: it proves the true ones, and also the negations of the false
ones. -/
theorem delta0_complete : ∀ (n : ℕ) (φ : Formula), φ.size = n → IsD0 φ → φ.ClosedBelow 0 →
    (Sat ρ₀ φ → Prov [φ]) ∧ (¬ Sat ρ₀ φ → Prov [neg φ]) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro φ hn hd hc
  cases hd with
  | eq a b =>
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · simp only [sat_eq] at hs
      exact prov_eq_of (prov_eval hc.1 []) (prov_eval hc.2 []) (by rw [hs]; exact prov_refl)
    · simp only [sat_eq] at hs
      exact prov_neq_of (prov_eval hc.1 []) (prov_eval hc.2 []) (prov_num_ne hs [])
  | lt a b =>
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · simp only [sat_lt] at hs
      exact prov_lt_of (prov_eval hc.1 []) (prov_eval hc.2 []) (prov_num_lt hs [])
    · simp only [sat_lt] at hs
      exact prov_nlt_of (prov_eval hc.1 []) (prov_eval hc.2 []) (prov_num_nlt hs [])
  | neg h =>
    rename_i ψ
    have := ih ψ.size (by simp [Formula.size] at hn; omega) ψ rfl h hc
    refine ⟨fun hs => this.2 (by simpa using hs), fun hs => prov_nn (this.1 (by simpa using hs))⟩
  | and h1 h2 =>
    rename_i φ ψ
    have i1 := ih φ.size (by simp [Formula.size] at hn; omega) φ rfl h1 hc.1
    have i2 := ih ψ.size (by simp [Formula.size] at hn; omega) ψ rfl h2 hc.2
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · simp only [sat_and] at hs
      exact prov_and (i1.1 hs.1) (i2.1 hs.2)
    · simp only [sat_and, not_and_or] at hs
      refine prov_nand ?_
      rcases hs with hs | hs
      · exact prov_mono (i1.2 hs) subs
      · exact prov_mono (i2.2 hs) subs
  | bex ht h =>
    rename_i t ψ
    have hc' : (and (lt (.var 0) t) ψ).ClosedBelow 1 := hc
    have htc : t.ClosedBelow 0 := Term.closedBelow0_of_fresh0 hc'.1.2 ht
    have hψc : ψ.ClosedBelow 1 := hc'.2
    set N := t.eval ρ₀
    have hinst : ∀ k, (ψ.inst 0 k).size < n ∧ IsD0 (ψ.inst 0 k) ∧ (ψ.inst 0 k).ClosedBelow 0 :=
      fun k => ⟨by rw [Formula.size_inst]; simp [Formula.size] at hn; omega, h.inst 0 k,
        Formula.closedBelow_inst k hψc⟩
    have hsat : Sat ρ₀ (.ex (.and (.lt (.var 0) t) ψ)) ↔ ∃ k < N, Sat ρ₀ (ψ.inst 0 k) := by
      rw [sat_bex ht]
      simp only [sat_inst0, N, Term.eval_closed0 htc (scons 0 ρ₀) ρ₀]
    have hsbt : Term.sb (num 0) 0 0 t = t := Term.sb_closed htc
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨k, hk, hks⟩ := hsat.1 hs
      obtain ⟨h1, h2, h3⟩ := hinst k
      have hk' := (ih _ h1 _ rfl h2 h3).1 hks
      rw [inst0_eq_subst0] at hk'
      refine prov_ex (num k) ?_
      simp only [subst0_and, subst0_lt, sb00_var0, Term.sb_closed htc]
      exact prov_and (prov_lt_of prov_refl (prov_eval htc []) (prov_num_lt hk [])) hk'
    · have hall : ∀ k < N, Prov (neg (subst0 (num k) ψ) :: []) := by
        intro k hk
        obtain ⟨h1, h2, h3⟩ := hinst k
        have := (ih _ h1 _ rfl h2 h3).2 (fun hks => hs (hsat.2 ⟨k, hk, hks⟩))
        rwa [inst0_eq_subst0] at this
      have hb := prov_ball hψc N [] hall
      refine prov_all (prov_nand ?_)
      simp only [List.map_nil]
      have := prov_rw (neg (lt (.var 1) (.var 0))) (prov_eq_symm (prov_eval htc [neg ψ]))
        (by simpa using hb)
      simpa using this

#print axioms Describability.delta0_complete

/-- Σ₁-completeness: if δ is bounded, has at most x₀ free, and δ(W) is true, then
PA ⊢ ∃x δ(x). -/
theorem sigma1_complete {δ : Formula} (hd : IsD0 δ) (hc : δ.ClosedBelow 1) {W : ℕ}
    (h : Sat (scons W ρ₀) δ) : Prov [ex δ] := by
  have := (delta0_complete _ (δ.inst 0 W) rfl (hd.inst 0 W) (Formula.closedBelow_inst W hc)).1
    ((sat_inst0 δ W).2 h)
  rw [inst0_eq_subst0] at this
  exact prov_ex _ this

#print axioms Describability.sigma1_complete

end Describability
