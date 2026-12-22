import Describability.PAEquiv2

/-!
# Equivalence of the PA calculus and textbook PA — Part 4: L1–L3 in the Hilbert system

Among the `baseAx` axioms of the sequent calculus, Q1–Q6 are axioms of the Hilbert system as well;
the order axioms L1–L3 are derived here in the Hilbert system from the <-definition,
from Q1–Q4 and by induction. The derivations are written for translated sequents (`HS Γ := ⊢ ⋁Γ`),
using the sequent rules proved in Part 2 (`hs_*`).

Auxiliary statements (by induction): ∀x (x = 0 ∨ ∃w x = Sw), ∀x (0 + x = x),
∀x∀y (Sx + y = S(x + y)).
-/

namespace Describability

namespace PAEquiv

open Formula Term

/-- Automatic closing of subset goals. -/
local macro "subs" : term =>
  `(by intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hx ⊢; tauto)

/-! ## Derived rules for translated sequents -/

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_swap {a b : Formula} {Δ : List Formula} (h : HS (a :: b :: Δ)) : HS (b :: a :: Δ) :=
  hs_wk h subs

#print axioms Describability.PAEquiv.hs_swap

-- Auxiliary lemma for ¬A when A is in the sequent; no separate counterpart in the paper (formalization tool).
theorem hs_em_mem {A : Formula} {Γ : List Formula} (h : A ∈ Γ) : HS (neg A :: Γ) := by
  refine htaut0 (fun v => ?_)
  rw [tv_disj_cons]
  cases hv : tv v A
  · simp [hv]
  · simp only [tv_neg, hv, Bool.not_true, Bool.false_or]
    exact (tv_disj v Γ).2 ⟨A, h, hv⟩

#print axioms Describability.PAEquiv.hs_em_mem

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_or_elim {φ ψ : Formula} {Δ : List Formula} (h : HS (Formula.or φ ψ :: Δ))
    (h1 : HS (neg φ :: Δ)) (h2 : HS (neg ψ :: Δ)) : HS Δ :=
  htaut3 (by pa_btauto) h h1 h2

#print axioms Describability.PAEquiv.hs_or_elim

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_imp_elim {φ ψ : Formula} {Δ : List Formula} (h : HS (imp φ ψ :: Δ))
    (h1 : HS (φ :: Δ)) : HS (ψ :: Δ) :=
  htaut2 (by pa_btauto) h h1

#print axioms Describability.PAEquiv.hs_imp_elim

-- Auxiliary lemma for rewriting with an equality; no separate counterpart in the paper (formalization tool).
theorem hs_rw (φ : Formula) {a b : Term} {Δ : List Formula} (hab : HS (eq a b :: Δ))
    (ha : HS (subst0 a φ :: Δ)) : HS (subst0 b φ :: Δ) := by
  have hL : HS (neg (eq a b) :: neg (subst0 a φ) :: subst0 b φ :: Δ) :=
    hs_leib φ (by simp) (by simp)
  refine hs_cut (eq a b) (hs_wk hab subs) ?_
  exact hs_cut (subst0 a φ) (hs_wk ha subs) (hs_wk hL subs)

#print axioms Describability.PAEquiv.hs_rw

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_eq_symm {a b : Term} {Δ : List Formula} (h : HS (eq a b :: Δ)) : HS (eq b a :: Δ) := by
  have := hs_rw (eq (.var 0) (Term.shiftT 1 a)) h (by simpa using hs_refl)
  simpa using this

#print axioms Describability.PAEquiv.hs_eq_symm

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_eq_trans {a b c : Term} {Δ : List Formula} (h1 : HS (eq a b :: Δ))
    (h2 : HS (eq b c :: Δ)) : HS (eq a c :: Δ) := by
  have := hs_rw (eq (Term.shiftT 1 a) (.var 0)) h2 (by simpa using h1)
  simpa using this

#print axioms Describability.PAEquiv.hs_eq_trans

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_congr_succ {a b : Term} {Δ : List Formula} (h : HS (eq a b :: Δ)) :
    HS (eq (.succ a) (.succ b) :: Δ) := by
  have := hs_rw (eq (.succ (Term.shiftT 1 a)) (.succ (.var 0))) h (by simpa using hs_refl)
  simpa using this

#print axioms Describability.PAEquiv.hs_congr_succ

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_congr_add {a a' b b' : Term} {Δ : List Formula} (ha : HS (eq a a' :: Δ))
    (hb : HS (eq b b' :: Δ)) : HS (eq (.add a b) (.add a' b') :: Δ) := by
  have h1 := hs_rw (eq (.add (Term.shiftT 1 a) (Term.shiftT 1 b)) (.add (.var 0) (Term.shiftT 1 b)))
    ha (by simpa using hs_refl)
  have h2 := hs_rw (eq (.add (Term.shiftT 1 a) (Term.shiftT 1 b)) (.add (Term.shiftT 1 a') (.var 0)))
    hb (by simpa using h1)
  simpa using h2

#print axioms Describability.PAEquiv.hs_congr_add

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_neq_of {a a' b b' : Term} {Δ : List Formula} (ha : HS (eq a a' :: Δ))
    (hb : HS (eq b b' :: Δ)) (h : HS (neg (eq a' b') :: Δ)) : HS (neg (eq a b) :: Δ) := by
  have h1 := hs_rw (neg (eq (.var 0) (Term.shiftT 1 b'))) (hs_eq_symm ha) (by simpa using h)
  have h2 := hs_rw (neg (eq (Term.shiftT 1 a) (.var 0))) (hs_eq_symm hb) (by simpa using h1)
  simpa using h2

#print axioms Describability.PAEquiv.hs_neq_of

-- Auxiliary lemma for a three-term disjunction as an assumption; no separate counterpart in the paper (formalization tool).
theorem hs_or3_elim {A B C : Formula} {Γ : List Formula} (hA : HS (neg A :: Γ))
    (hB : HS (neg B :: Γ)) (hC : HS (neg C :: Γ)) :
    HS (neg (Formula.or A (Formula.or B C)) :: Γ) :=
  htaut3 (by pa_btauto) hA hB hC

#print axioms Describability.PAEquiv.hs_or3_elim

-- Auxiliary lemma for a three-term disjunction as a conclusion; no separate counterpart in the paper (formalization tool).
theorem hs_flat3 {T X Y Z : Formula} (h : HS (T :: X :: Y :: Z :: [])) :
    HS (T :: Formula.or X (Formula.or Y Z) :: []) :=
  htaut1 (by pa_btauto) h

#print axioms Describability.PAEquiv.hs_flat3

/-! ## Axiom instances -/

-- Auxiliary lemma for double ∀-instantiation; no separate counterpart in the paper (formalization tool).
theorem hprov_inst2 {B : Formula} (h : HProv (all (all B))) (s t : Term) :
    HProv (subst0 t (Formula.sb s 0 1 B)) :=
  HProv.mp (HProv.allInst _ t) (HProv.mp (HProv.allInst (all B) s) h)

#print axioms Describability.PAEquiv.hprov_inst2

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem sbT_shiftT_succ (t₀ : Term) (k : ℕ) (s : Term) :
    Term.sb t₀ 0 k (Term.shiftT (k + 1) s) = Term.shiftT k s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [Term.shiftT, Term.rename] at ih ⊢; simp [ih]
  | add a b iha ihb => simp only [Term.shiftT, Term.rename] at iha ihb ⊢; simp [iha, ihb]
  | mul a b iha ihb => simp only [Term.shiftT, Term.rename] at iha ihb ⊢; simp [iha, ihb]
  | var i =>
    simp only [Term.shiftT, Term.rename, Term.sb, Term.sbVar]
    simp [show ¬ (i + (k + 1) < k) by omega, show i + (k + 1) ≠ k by omega]

#print axioms Describability.PAEquiv.sbT_shiftT_succ

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_Q1 (t : Term) (Δ : List Formula) : HS (neg (eq (succ t) zero) :: Δ) := by
  have h := HProv.mp (HProv.allInst _ t)
    (HProv.nonlog (φ := all (neg (.eq (succ (.var 0)) zero))) (by simp [hAx, baseAx]))
  exact hs_axm (by simpa using h)

#print axioms Describability.PAEquiv.hs_Q1

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_Q2 (s t : Term) (Δ : List Formula) :
    HS (imp (eq (succ s) (succ t)) (eq s t) :: Δ) := by
  have h := hprov_inst2 (HProv.nonlog (φ := all (all (imp (.eq (succ (.var 1)) (succ (.var 0)))
    (.eq (.var 1) (.var 0))))) (by simp [hAx, baseAx])) s t
  exact hs_axm (by simpa [imp, Formula.or, Formula.sb] using h)

#print axioms Describability.PAEquiv.hs_Q2

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_Q3 (t : Term) (Δ : List Formula) : HS (eq (add t zero) t :: Δ) := by
  have h := HProv.mp (HProv.allInst _ t)
    (HProv.nonlog (φ := all (.eq (add (.var 0) zero) (.var 0))) (by simp [hAx, baseAx]))
  exact hs_axm (by simpa using h)

#print axioms Describability.PAEquiv.hs_Q3

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_Q4 (s t : Term) (Δ : List Formula) :
    HS (eq (add s (succ t)) (succ (add s t)) :: Δ) := by
  have h := hprov_inst2 (HProv.nonlog (φ := all (all (.eq (add (.var 1) (succ (.var 0)))
    (succ (add (.var 1) (.var 0)))))) (by simp [hAx, baseAx])) s t
  exact hs_axm (by simpa [Formula.sb] using h)

#print axioms Describability.PAEquiv.hs_Q4

/-- Instance of the <-definition: s < t ↔ ∃z (s + Sz = t). -/
def ltInst (s t : Term) : Formula :=
  iff (lt s t) (ex (eq (add (Term.shiftT 1 s) (succ (.var 0))) (Term.shiftT 1 t)))

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hprov_ltInst (s t : Term) : HProv (ltInst s t) := by
  have h := hprov_inst2 (HProv.nonlog (φ := ltDef) (by simp [hAx])) s t
  have e : subst0 t (Formula.sb s 0 1
      (iff (lt (.var 1) (.var 0)) (ex (eq (add (.var 2) (succ (.var 0))) (.var 1))))) =
      ltInst s t := by
    simp [ltInst, iff, imp, Formula.or, Formula.sb, subst0, Term.sb, Term.sbVar, Term.shiftT_zero,
      sbT_shiftT_succ]
  exact e ▸ h

#print axioms Describability.PAEquiv.hprov_ltInst

-- Auxiliary lemma for <-introduction with a witness; no separate counterpart in the paper (formalization tool).
theorem hs_lt_intro {s t : Term} (u : Term) {Δ : List Formula}
    (h : HS (eq (add s (succ u)) t :: Δ)) : HS (lt s t :: Δ) := by
  have hex : HS (ex (eq (add (Term.shiftT 1 s) (succ (.var 0))) (Term.shiftT 1 t)) :: Δ) :=
    hs_ex u (by simpa using h)
  exact htaut2 (A₁ := ltInst s t) (by simp only [ltInst]; pa_btauto) (hprov_ltInst s t) hex

#print axioms Describability.PAEquiv.hs_lt_intro

-- Auxiliary lemma for unfolding a <-assumption; no separate counterpart in the paper (formalization tool).
theorem hs_lt_elim {s t : Term} {Δ : List Formula}
    (h : HS (neg (eq (add (Term.shiftT 1 s) (succ (.var 0))) (Term.shiftT 1 t)) :: Δ.map shift)) :
    HS (neg (lt s t) :: Δ) := by
  have hn := hs_all h
  exact htaut2 (A₁ := ltInst s t) (by simp only [ltInst]; pa_btauto) (hprov_ltInst s t) hn

#print axioms Describability.PAEquiv.hs_lt_elim

/-! ## Auxiliary statements proved by induction -/

-- Auxiliary lemma for ∀x (x = 0 ∨ ∃w x = Sw); no separate counterpart in the paper (formalization tool).
theorem hs_zs_all : HS [all (Formula.or (eq (.var 0) .zero) (ex (eq (.var 1) (succ (.var 0)))))] := by
  refine hs_ind _ ?_ ?_
  · show HS (Formula.or (eq .zero .zero) (ex (eq .zero (succ (.var 0)))) :: [])
    exact htaut1 (by pa_btauto) (hs_refl (t := .zero) (Δ := [ex (eq .zero (succ (.var 0)))]))
  · show HS (neg (Formula.or (eq (.var 0) .zero) (ex (eq (.var 1) (succ (.var 0))))) ::
      Formula.or (eq (succ (.var 0)) .zero) (ex (eq (succ (.var 1)) (succ (.var 0)))) :: [])
    have h : HS (ex (eq (succ (.var 1)) (succ (.var 0))) :: []) :=
      hs_ex (.var 0) (hs_refl (t := succ (.var 0)))
    exact htaut1 (by pa_btauto) h

#print axioms Describability.PAEquiv.hs_zs_all

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_zs (t : Term) (Δ : List Formula) :
    HS (Formula.or (eq t .zero) (ex (eq (Term.shiftT 1 t) (succ (.var 0)))) :: Δ) := by
  have h := HProv.mp (HProv.allInst _ t) ((hs_single_iff _).1 hs_zs_all)
  exact hs_axm (by simpa [Formula.or, Formula.sb, subst0] using h)

#print axioms Describability.PAEquiv.hs_zs

-- Auxiliary lemma for ∀x (0 + x = x); no separate counterpart in the paper (formalization tool).
theorem hs_zero_add_all : HS [all (eq (add .zero (.var 0)) (.var 0))] := by
  refine hs_ind _ ?_ ?_
  · exact hs_Q3 .zero []
  · show HS (neg (eq (add .zero (.var 0)) (.var 0)) ::
      eq (add .zero (succ (.var 0))) (succ (.var 0)) :: [])
    exact hs_swap (hs_eq_trans (hs_Q4 _ _ _) (hs_congr_succ (hs_ax (by simp))))

#print axioms Describability.PAEquiv.hs_zero_add_all

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_zero_add (t : Term) (Δ : List Formula) : HS (eq (add .zero t) t :: Δ) := by
  have h := HProv.mp (HProv.allInst _ t) ((hs_single_iff _).1 hs_zero_add_all)
  exact hs_axm (by simpa using h)

#print axioms Describability.PAEquiv.hs_zero_add

-- Auxiliary lemma for ∀x∀y (Sx + y = S(x + y)); no separate counterpart in the paper (formalization tool).
theorem hs_succ_add_all :
    HS [all (all (eq (add (succ (.var 1)) (.var 0)) (succ (add (.var 1) (.var 0)))))] := by
  refine hs_gen (hs_ind _ ?_ ?_)
  · show HS (eq (add (succ (.var 0)) .zero) (succ (add (.var 0) .zero)) :: [])
    exact hs_eq_trans (hs_Q3 _ _) (hs_congr_succ (hs_eq_symm (hs_Q3 _ _)))
  · show HS (neg (eq (add (succ (.var 1)) (.var 0)) (succ (add (.var 1) (.var 0)))) ::
      eq (add (succ (.var 1)) (succ (.var 0))) (succ (add (.var 1) (succ (.var 0)))) :: [])
    set Δ := [neg (eq (add (succ (.var 1)) (.var 0)) (succ (add (.var 1) (.var 0))))]
    have ih : HS (eq (add (succ (.var 1)) (.var 0)) (succ (add (.var 1) (.var 0))) :: Δ) :=
      hs_ax (by simp [Δ])
    exact hs_swap (hs_eq_trans (hs_Q4 _ _ _) (hs_eq_trans (hs_congr_succ ih)
      (hs_congr_succ (hs_eq_symm (hs_Q4 _ _ _)))))

#print axioms Describability.PAEquiv.hs_succ_add_all

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_succ_add (s t : Term) (Δ : List Formula) :
    HS (eq (add (succ s) t) (succ (add s t)) :: Δ) := by
  have h := hprov_inst2 ((hs_single_iff _).1 hs_succ_add_all) s t
  exact hs_axm (by simpa [Formula.sb] using h)

#print axioms Describability.PAEquiv.hs_succ_add

/-! ## L1–L3 -/

-- Auxiliary lemma for L1 in the Hilbert system; no separate counterpart in the paper (formalization tool).
theorem hs_L1 : HS [all (neg (lt (.var 0) .zero))] := by
  refine hs_gen (hs_lt_elim (Δ := []) ?_)
  show HS (neg (eq (add (.var 1) (succ (.var 0))) .zero) :: [])
  exact hs_neq_of (hs_Q4 _ _ _) hs_refl (hs_Q1 _ _)

#print axioms Describability.PAEquiv.hs_L1

-- Auxiliary lemma for L2a in the Hilbert system; no separate counterpart in the paper (formalization tool).
theorem hs_L2a : HS [all (all (imp (lt (.var 1) (succ (.var 0)))
    (Formula.or (lt (.var 1) (.var 0)) (eq (.var 1) (.var 0)))))] := by
  refine hs_gen (hs_gen ?_)
  suffices h : HS [neg (lt (.var 1) (succ (.var 0))), lt (.var 1) (.var 0), eq (.var 1) (.var 0)] by
    exact htaut1 (by pa_btauto) h
  refine hs_lt_elim (Δ := [lt (.var 1) (.var 0), eq (.var 1) (.var 0)]) ?_
  show HS (neg (eq (add (.var 2) (succ (.var 0))) (succ (.var 1))) ::
    [lt (.var 2) (.var 1), eq (.var 2) (.var 1)])
  set Δa := [neg (eq (add (.var 2) (succ (.var 0))) (succ (.var 1))), lt (.var 2) (.var 1),
    eq (.var 2) (.var 1)]
  refine hs_or_elim (hs_zs (.var 0) Δa) ?_ ?_
  · -- z = 0: x + S0 = Sy, hence Sx = Sy, x = y
    set Δ0 := neg (eq (.var 0) .zero) :: Δa
    have e1 : HS (eq (add (.var 2) (succ (.var 0))) (succ (.var 2)) :: Δ0) :=
      hs_eq_trans (hs_congr_add hs_refl (hs_congr_succ (hs_ax (by simp [Δ0]))))
        (hs_eq_trans (hs_Q4 _ _ _) (hs_congr_succ (hs_Q3 _ _)))
    have e2 : HS (eq (succ (.var 2)) (succ (.var 1)) :: Δ0) :=
      hs_eq_trans (hs_eq_symm e1) (hs_ax (by simp [Δ0, Δa]))
    have e3 : HS (eq (.var 2) (.var 1) :: Δ0) := hs_imp_elim (hs_Q2 _ _ _) e2
    exact hs_wk e3 (by intro x hx; simp only [List.mem_cons] at hx
                       rcases hx with rfl | hx
                       · simp [Δ0, Δa]
                       · exact hx)
  · -- z = Sw: x + Sw = y, hence x < y
    refine hs_all ?_
    show HS (neg (eq (.var 1) (succ (.var 0))) ::
      [neg (eq (add (.var 3) (succ (.var 1))) (succ (.var 2))), lt (.var 3) (.var 2),
        eq (.var 3) (.var 2)])
    set Δs := [neg (eq (.var 1) (succ (.var 0))),
      neg (eq (add (.var 3) (succ (.var 1))) (succ (.var 2))), lt (.var 3) (.var 2),
        eq (.var 3) (.var 2)]
    have hz : HS (eq (.var 1) (succ (.var 0)) :: Δs) := hs_ax (by simp [Δs])
    have hx : HS (eq (add (.var 3) (succ (.var 1))) (succ (.var 2)) :: Δs) := hs_ax (by simp [Δs])
    have e1 : HS (eq (succ (add (.var 3) (succ (.var 0)))) (succ (.var 2)) :: Δs) :=
      hs_eq_trans (hs_eq_symm (hs_Q4 _ _ _))
        (hs_eq_trans (hs_congr_add hs_refl (hs_congr_succ (hs_eq_symm hz))) hx)
    have e2 : HS (lt (.var 3) (.var 2) :: Δs) :=
      hs_lt_intro (.var 0) (hs_imp_elim (hs_Q2 _ _ _) e1)
    exact hs_wk e2 (by intro x hx; simp only [List.mem_cons] at hx
                       rcases hx with rfl | hx
                       · simp [Δs]
                       · exact hx)

#print axioms Describability.PAEquiv.hs_L2a

-- Auxiliary lemma for L2b in the Hilbert system; no separate counterpart in the paper (formalization tool).
theorem hs_L2b : HS [all (all (imp (Formula.or (lt (.var 1) (.var 0)) (eq (.var 1) (.var 0)))
    (lt (.var 1) (succ (.var 0)))))] := by
  refine hs_gen (hs_gen ?_)
  have hA : HS [neg (lt (.var 1) (.var 0)), lt (.var 1) (succ (.var 0))] := by
    refine hs_lt_elim (Δ := [lt (.var 1) (succ (.var 0))]) ?_
    show HS (neg (eq (add (.var 2) (succ (.var 0))) (.var 1)) :: [lt (.var 2) (succ (.var 1))])
    have e : HS (lt (.var 2) (succ (.var 1)) :: [neg (eq (add (.var 2) (succ (.var 0))) (.var 1))]) :=
      hs_lt_intro (succ (.var 0)) (hs_eq_trans (hs_Q4 _ _ _) (hs_congr_succ (hs_ax (by simp))))
    exact hs_swap e
  have hB : HS [neg (eq (.var 1) (.var 0)), lt (.var 1) (succ (.var 0))] := by
    have e : HS (lt (.var 1) (succ (.var 0)) :: [neg (eq (.var 1) (.var 0))]) :=
      hs_lt_intro .zero (hs_eq_trans (hs_Q4 _ _ _) (hs_eq_trans (hs_congr_succ (hs_Q3 _ _))
        (hs_congr_succ (hs_ax (by simp)))))
    exact hs_swap e
  exact htaut2 (by pa_btauto) hA hB

#print axioms Describability.PAEquiv.hs_L2b

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_L2b_inst (s t : Term) (Δ : List Formula) :
    HS (imp (Formula.or (lt s t) (eq s t)) (lt s (succ t)) :: Δ) := by
  have h := hprov_inst2 ((hs_single_iff _).1 hs_L2b) s t
  exact hs_axm (by simpa [imp, Formula.or, Formula.sb] using h)

#print axioms Describability.PAEquiv.hs_L2b_inst

-- Auxiliary lemma for L3 (trichotomy) in the Hilbert system, by induction on y; no separate
-- counterpart in the paper (formalization tool).
theorem hs_L3 : HS [all (all (Formula.or (lt (.var 1) (.var 0))
    (Formula.or (eq (.var 1) (.var 0)) (lt (.var 0) (.var 1)))))] := by
  refine hs_gen (hs_ind _ ?_ ?_)
  · -- base case: x < 0 ∨ x = 0 ∨ 0 < x
    show HS (Formula.or (lt (.var 0) .zero) (Formula.or (eq (.var 0) .zero) (lt .zero (.var 0))) :: [])
    suffices h : HS [lt (.var 0) .zero, eq (.var 0) .zero, lt .zero (.var 0)] by
      exact htaut1 (by pa_btauto) h
    refine hs_or_elim (hs_zs (.var 0) _) (hs_em_mem (by simp)) ?_
    refine hs_all ?_
    show HS (neg (eq (.var 1) (succ (.var 0))) :: [lt (.var 1) .zero, eq (.var 1) .zero,
      lt .zero (.var 1)])
    set Δb := [neg (eq (.var 1) (succ (.var 0))), lt (.var 1) .zero, eq (.var 1) .zero,
      lt .zero (.var 1)]
    have e : HS (lt .zero (.var 1) :: Δb) :=
      hs_lt_intro (.var 0) (hs_eq_trans (hs_Q4 _ _ _) (hs_eq_trans
        (hs_congr_succ (hs_zero_add _ _)) (hs_eq_symm (hs_ax (by simp [Δb])))))
    exact hs_wk e (by intro x hx; simp only [List.mem_cons] at hx
                      rcases hx with rfl | hx
                      · simp [Δb]
                      · exact hx)
  · -- step
    show HS (neg (Formula.or (lt (.var 1) (.var 0))
        (Formula.or (eq (.var 1) (.var 0)) (lt (.var 0) (.var 1)))) ::
      Formula.or (lt (.var 1) (succ (.var 0)))
        (Formula.or (eq (.var 1) (succ (.var 0))) (lt (succ (.var 0)) (.var 1))) :: [])
    have hA : HS [neg (lt (.var 1) (.var 0)), lt (.var 1) (succ (.var 0)),
        eq (.var 1) (succ (.var 0)), lt (succ (.var 0)) (.var 1)] :=
      htaut1 (by pa_btauto) (hs_L2b_inst (.var 1) (.var 0) [neg (lt (.var 1) (.var 0)),
        lt (.var 1) (succ (.var 0)), eq (.var 1) (succ (.var 0)), lt (succ (.var 0)) (.var 1)])
    have hB : HS [neg (eq (.var 1) (.var 0)), lt (.var 1) (succ (.var 0)),
        eq (.var 1) (succ (.var 0)), lt (succ (.var 0)) (.var 1)] :=
      htaut1 (by pa_btauto) (hs_L2b_inst (.var 1) (.var 0) [neg (eq (.var 1) (.var 0)),
        lt (.var 1) (succ (.var 0)), eq (.var 1) (succ (.var 0)), lt (succ (.var 0)) (.var 1)])
    have hC : HS [neg (lt (.var 0) (.var 1)), lt (.var 1) (succ (.var 0)),
        eq (.var 1) (succ (.var 0)), lt (succ (.var 0)) (.var 1)] := by
      refine hs_lt_elim ?_
      show HS (neg (eq (add (.var 1) (succ (.var 0))) (.var 2)) ::
        [lt (.var 2) (succ (.var 1)), eq (.var 2) (succ (.var 1)), lt (succ (.var 1)) (.var 2)])
      set Δc := [neg (eq (add (.var 1) (succ (.var 0))) (.var 2)), lt (.var 2) (succ (.var 1)),
        eq (.var 2) (succ (.var 1)), lt (succ (.var 1)) (.var 2)]
      refine hs_or_elim (hs_zs (.var 0) Δc) ?_ ?_
      · -- z = 0: x = y + S0 = Sy
        set Δ0 := neg (eq (.var 0) .zero) :: Δc
        have hx : HS (eq (add (.var 1) (succ (.var 0))) (.var 2) :: Δ0) := hs_ax (by simp [Δ0, Δc])
        have hz : HS (eq (.var 0) .zero :: Δ0) := hs_ax (by simp [Δ0])
        have e : HS (eq (.var 2) (succ (.var 1)) :: Δ0) :=
          hs_eq_trans (hs_eq_symm hx)
            (hs_eq_trans (hs_congr_add hs_refl (hs_congr_succ hz))
              (hs_eq_trans (hs_Q4 _ _ _) (hs_congr_succ (hs_Q3 _ _))))
        exact hs_wk e (by intro x hx; simp only [List.mem_cons] at hx
                          rcases hx with rfl | hx
                          · simp [Δ0, Δc]
                          · exact hx)
      · -- z = Sw: Sy + Sw = y + SSw = x, hence Sy < x
        refine hs_all ?_
        show HS (neg (eq (.var 1) (succ (.var 0))) ::
          [neg (eq (add (.var 2) (succ (.var 1))) (.var 3)), lt (.var 3) (succ (.var 2)),
            eq (.var 3) (succ (.var 2)), lt (succ (.var 2)) (.var 3)])
        set Δw := [neg (eq (.var 1) (succ (.var 0))),
          neg (eq (add (.var 2) (succ (.var 1))) (.var 3)), lt (.var 3) (succ (.var 2)),
            eq (.var 3) (succ (.var 2)), lt (succ (.var 2)) (.var 3)]
        have e1 : HS (eq (add (succ (.var 2)) (succ (.var 0)))
            (add (.var 2) (succ (succ (.var 0)))) :: Δw) :=
          hs_eq_trans (hs_Q4 _ _ _) (hs_eq_trans (hs_congr_succ (hs_succ_add _ _ _))
            (hs_eq_trans (hs_congr_succ (hs_eq_symm (hs_Q4 _ _ _))) (hs_eq_symm (hs_Q4 _ _ _))))
        have hz : HS (eq (.var 1) (succ (.var 0)) :: Δw) := hs_ax (by simp [Δw])
        have hx : HS (eq (add (.var 2) (succ (.var 1))) (.var 3) :: Δw) := hs_ax (by simp [Δw])
        have e2 : HS (eq (add (.var 2) (succ (succ (.var 0)))) (.var 3) :: Δw) :=
          hs_eq_trans (hs_congr_add hs_refl (hs_congr_succ (hs_eq_symm hz))) hx
        have e3 : HS (lt (succ (.var 2)) (.var 3) :: Δw) :=
          hs_lt_intro (.var 0) (hs_eq_trans e1 e2)
        exact hs_wk e3 (by intro x hx; simp only [List.mem_cons] at hx
                           rcases hx with rfl | hx
                           · simp [Δw]
                           · exact hx)
    exact hs_flat3 (hs_or3_elim hA hB hC)

#print axioms Describability.PAEquiv.hs_L3

/-- No separate counterpart in the paper (needed for the agreement of the two axiomatizations
of PA): every `baseAx` axiom of the sequent calculus (Q1–Q6, L1–L3) is provable in textbook
(Hilbert-style) PA; L1–L3 from the <-definition by induction. -/
theorem hprov_baseAx : ∀ φ ∈ baseAx, HProv φ := by
  intro φ hφ
  have hq : ∀ ψ ∈ baseAx.take 6, HProv ψ := fun ψ h => HProv.nonlog (List.mem_append_left _ h)
  simp only [baseAx, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hq _ (by simp [baseAx])
  · exact hq _ (by simp [baseAx])
  · exact hq _ (by simp [baseAx])
  · exact hq _ (by simp [baseAx])
  · exact hq _ (by simp [baseAx])
  · exact hq _ (by simp [baseAx])
  · exact (hs_single_iff _).1 hs_L1
  · exact (hs_single_iff _).1 hs_L2a
  · exact (hs_single_iff _).1 hs_L2b
  · exact (hs_single_iff _).1 hs_L3

#print axioms Describability.PAEquiv.hprov_baseAx

end PAEquiv

end Describability
