import Describability.PAEquiv2

/-!
# Equivalence of the PA calculus and textbook PA — part 3: Hilbert ⊢ φ ⇒ `Prov [φ]`

The sequent calculus (`Prov`) derives every axiom of the Hilbert system and is closed under modus
ponens and generalization. The derivation of the <-definition (∀x∀y (x < y ↔ ∃z (x + Sz = y)))
is by induction on y using L1–L3 and Q1–Q4; for this we first prove the auxiliary statement
∀x∀z (x < x + Sz) by induction on z.
-/

namespace Describability

namespace PAEquiv

open Formula Term

/-! ## Syntactic auxiliary lemmas -/

-- Auxiliary lemma for undoing a shift by substituting the variable 0; no separate counterpart in the paper (formalization tool).
theorem sbT_unshift (k : ℕ) (t : Term) :
    Term.sb (.var 0) 0 k (Term.sb (.var 1) 2 (k + 1) t) = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]
  | add a b iha ihb => simp [iha, ihb]
  | mul a b iha ihb => simp [iha, ihb]
  | var i =>
    simp only [Term.sb, Term.sbVar]
    by_cases h1 : i < k + 1
    · by_cases h2 : i < k
      · simp [h1, h2, Term.sb, Term.sbVar]
      · have : i = k := by omega
        subst this
        simp [Term.sb, Term.sbVar, Term.shiftT, Term.rename]
    · by_cases h4 : i = k + 1
      · subst h4
        simp [Term.sb, Term.sbVar, Term.shiftT, Term.rename, show ¬ (1 + (k + 1) < k) by omega,
          show 1 + (k + 1) ≠ k by omega]
      · have : ¬ (i - 1 + 2 < k) := by omega
        have h5 : i - 1 + 2 ≠ k := by omega
        simp [h1, h4, this, h5, Term.sb, Term.sbVar]
        omega

#print axioms Describability.PAEquiv.sbT_unshift

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem sbF_unshift (k : ℕ) (φ : Formula) :
    Formula.sb (.var 0) 0 k (Formula.sb (.var 1) 2 (k + 1) φ) = φ := by
  induction φ generalizing k with
  | eq a b => simp [Formula.sb, sbT_unshift]
  | lt a b => simp [Formula.sb, sbT_unshift]
  | neg φ ih => simp [Formula.sb, ih]
  | and φ ψ ih1 ih2 => simp [Formula.sb, ih1, ih2]
  | ex φ ih => simp [Formula.sb, ih (k + 1)]

#print axioms Describability.PAEquiv.sbF_unshift

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem subst0_var0_unshift (φ : Formula) : subst0 (.var 0) (Formula.sb (.var 1) 2 1 φ) = φ :=
  sbF_unshift 0 φ

#print axioms Describability.PAEquiv.subst0_var0_unshift

/-! ## Derived rules in the sequent calculus -/

/-- Automatic closing of subset goals. -/
local macro "subs" : term =>
  `(by intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hx ⊢; tauto)

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_imp_intro {φ ψ : Formula} {Δ : List Formula} (h : Prov (neg φ :: ψ :: Δ)) :
    Prov (imp φ ψ :: Δ) :=
  prov_or_intro h

#print axioms Describability.PAEquiv.prov_imp_intro

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_nimp {φ ψ : Formula} {Δ : List Formula} (h1 : Prov (φ :: Δ)) (h2 : Prov (neg ψ :: Δ)) :
    Prov (neg (imp φ ψ) :: Δ) :=
  prov_nn (prov_and (prov_nn h1) h2)

#print axioms Describability.PAEquiv.prov_nimp

-- Auxiliary lemma for instantiating a ∀-assumption; no separate counterpart in the paper (formalization tool).
theorem prov_hyp_all {φ : Formula} {Δ : List Formula} (h : neg (all φ) ∈ Δ) (t : Term) :
    Prov (subst0 t φ :: Δ) :=
  prov_inst_all (prov_ax h) t

#print axioms Describability.PAEquiv.prov_hyp_all

-- Auxiliary lemma for using the first conjunct of a ∧-assumption; no separate counterpart in the paper (formalization tool).
theorem prov_use_and1 {A B : Formula} {Δ : List Formula} (hm : neg (and A B) ∈ Δ)
    (h : Prov (neg A :: Δ)) : Prov Δ := by
  have hA : Prov (A :: Δ) :=
    prov_mono (prov_nand (prov_mono (prov_em A []) subs : Prov (neg A :: neg B :: [A])))
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact List.mem_cons_of_mem _ hm
          · exact List.mem_cons_self ..)
  exact prov_cut A hA h

#print axioms Describability.PAEquiv.prov_use_and1

-- Auxiliary lemma for using an implication assumption; no separate counterpart in the paper (formalization tool).
theorem prov_use_imp {A C : Formula} {Δ : List Formula} (hm : neg (imp A C) ∈ Δ)
    (hA : Prov (A :: Δ)) (h : Prov (neg C :: Δ)) : Prov Δ :=
  prov_cut C (prov_imp_elim (prov_ax hm) hA) h

#print axioms Describability.PAEquiv.prov_use_imp

/-! ## The Hilbert axioms in the sequent calculus -/

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_PAx {φ : Formula} (h : PAx φ) : Prov [φ] := by
  cases h with
  | a1 φ ψ =>
    exact prov_imp_intro (prov_mono (prov_imp_intro (prov_mono (prov_em' φ []) subs :
      Prov (neg ψ :: φ :: [neg φ]))) subs)
  | a2 φ ψ χ =>
    have s1 : Prov (neg (imp ψ χ) :: [neg ψ, neg φ, χ]) :=
      prov_nimp (prov_ax (by simp)) (prov_mono (prov_em χ []) subs)
    have s2 : Prov (neg (imp φ (imp ψ χ)) :: [neg ψ, neg φ, χ]) :=
      prov_nimp (prov_ax (by simp)) s1
    have s3 : Prov (neg (imp φ ψ) :: [neg (imp φ (imp ψ χ)), neg φ, χ]) :=
      prov_nimp (prov_ax (by simp)) (prov_mono s2 subs)
    have s4 : Prov (imp φ χ :: [neg (imp φ ψ), neg (imp φ (imp ψ χ))]) :=
      prov_imp_intro (prov_mono s3 subs)
    have s5 : Prov (imp (imp φ ψ) (imp φ χ) :: [neg (imp φ (imp ψ χ))]) :=
      prov_imp_intro (prov_mono s4 subs)
    exact prov_imp_intro (prov_swap s5)
  | a3 φ ψ =>
    have s1 : Prov (neg (imp (neg ψ) (neg φ)) :: [neg φ, ψ]) :=
      prov_nimp (prov_mono (prov_em ψ []) subs) (prov_nn (prov_ax (by simp)))
    exact prov_imp_intro (prov_mono (prov_imp_intro (prov_mono s1 subs) :
      Prov (imp φ ψ :: [neg (imp (neg ψ) (neg φ))])) subs)
  | k1 φ ψ =>
    exact prov_imp_intro (prov_nand (prov_mono (prov_em φ []) subs))
  | k2 φ ψ =>
    exact prov_imp_intro (prov_nand (prov_mono (prov_em ψ []) subs))
  | k3 φ ψ =>
    have s1 : Prov (and φ ψ :: [neg φ, neg ψ]) := prov_and (prov_ax (by simp)) (prov_ax (by simp))
    exact prov_imp_intro (prov_mono (prov_imp_intro (prov_mono s1 subs) :
      Prov (imp ψ (and φ ψ) :: [neg φ])) subs)

#print axioms Describability.PAEquiv.prov_PAx

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_allInst (φ : Formula) (t : Term) : Prov [imp (all φ) (subst0 t φ)] :=
  prov_imp_intro (prov_mono (prov_hyp_all (φ := φ) (Δ := [neg (all φ)]) (by simp) t) subs)

#print axioms Describability.PAEquiv.prov_allInst

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_allImp (ψ φ : Formula) : Prov [imp (all (imp (shift ψ) φ)) (imp ψ (all φ))] := by
  set A := imp (shift ψ) φ
  -- in the shifted context: ¬∀(shifted A), ¬(shift ψ)
  have hA : Prov (A :: [neg (all (Formula.sb (.var 1) 2 1 A)), neg (shift ψ)]) := by
    have := prov_hyp_all (φ := Formula.sb (.var 1) 2 1 A)
      (Δ := [neg (all (Formula.sb (.var 1) 2 1 A)), neg (shift ψ)]) (by simp) (.var 0)
    rwa [subst0_var0_unshift] at this
  have hφ : Prov (φ :: [neg (all (Formula.sb (.var 1) 2 1 A)), neg (shift ψ)]) :=
    prov_imp_elim hA (prov_ax (by simp))
  have hall : Prov (all φ :: [neg (all A), neg ψ]) :=
    prov_all (Δ := [neg (all A), neg ψ]) (prov_nn hφ)
  exact prov_imp_intro (prov_mono (prov_imp_intro (prov_mono hall subs) :
    Prov (imp ψ (all φ) :: [neg (all A)])) subs)

#print axioms Describability.PAEquiv.prov_allImp

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_exAll (φ : Formula) : Prov [imp (ex φ) (neg (all (neg φ)))] := by
  set φ' := Formula.sb (.var 1) 2 1 φ
  have h1 : Prov (ex (neg (neg φ')) :: [neg φ]) := by
    refine prov_ex (.var 0) ?_
    have e : subst0 (.var 0) (neg (neg φ')) = neg (neg φ) := by
      simp only [subst0_neg, φ']; rw [subst0_var0_unshift]
    rw [e]
    exact prov_nn (prov_ax (by simp))
  have h2 : Prov (neg φ :: [shift (neg (all (neg φ)))]) :=
    prov_mono (prov_nn h1 : Prov (neg (all (neg φ')) :: [neg φ])) subs
  exact prov_imp_intro (prov_all (Δ := [neg (all (neg φ))]) h2)

#print axioms Describability.PAEquiv.prov_exAll

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_allEx (φ : Formula) : Prov [imp (neg (all (neg φ))) (ex φ)] := by
  set φ' := Formula.sb (.var 1) 2 1 φ
  have h1 : Prov (ex φ' :: [neg (neg (neg φ))]) := by
    refine prov_ex (.var 0) ?_
    rw [subst0_var0_unshift]
    exact prov_swap (prov_nn (prov_em φ []))
  have h2 : Prov (all (neg φ) :: [ex φ]) :=
    prov_all (Δ := [ex φ]) (prov_swap h1 : Prov (neg (neg (neg φ)) :: [ex φ']))
  exact prov_imp_intro (prov_nn h2)

#print axioms Describability.PAEquiv.prov_allEx

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_leibAx (s t : Term) (φ : Formula) :
    Prov [imp (eq s t) (imp (subst0 s φ) (subst0 t φ))] := by
  have h : Prov (neg (eq s t) :: [neg (subst0 s φ), subst0 t φ]) := prov_leib φ (by simp) (by simp)
  exact prov_imp_intro (prov_mono (prov_imp_intro (prov_mono h subs) :
    Prov (imp (subst0 s φ) (subst0 t φ) :: [neg (eq s t)])) subs)

#print axioms Describability.PAEquiv.prov_leibAx

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_indAx (φ : Formula) :
    Prov [imp (and (subst0 .zero φ) (all (imp φ (substS φ)))) (all φ)] := by
  set χ := imp φ (substS φ)
  set Γ2 := [neg φ, substS φ, shift (neg (subst0 .zero φ)), neg (all (Formula.sb (.var 1) 2 1 χ))]
  have hχ : Prov (χ :: Γ2) := by
    have := prov_hyp_all (φ := Formula.sb (.var 1) 2 1 χ) (Δ := Γ2) (by simp [Γ2]) (.var 0)
    rwa [subst0_var0_unshift] at this
  have hS : Prov (substS φ :: Γ2) := prov_imp_elim hχ (prov_ax (by simp [Γ2]))
  have h2 : Prov (neg φ :: substS φ :: [neg (subst0 .zero φ), neg (all χ)].map shift) :=
    prov_mono hS (by intro x hx; simp only [List.mem_cons] at hx
                     rcases hx with rfl | hx
                     · simp
                     · exact hx)
  have h1 : Prov (subst0 .zero φ :: [neg (subst0 .zero φ), neg (all χ)]) := prov_ax (by simp)
  have hind := prov_ind φ h1 h2
  exact prov_imp_intro (prov_nand (prov_mono hind subs))

#print axioms Describability.PAEquiv.prov_indAx

/-! ## Derivation of the <-definition in the sequent calculus -/

/-- The core of the <-definition (x = variable 1, y = variable 0). -/
def ltBody : Formula := iff (lt (.var 1) (.var 0)) (ex (eq (add (.var 2) (succ (.var 0))) (.var 1)))

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem ltDef_eq : ltDef = all (all ltBody) := rfl

#print axioms Describability.PAEquiv.ltDef_eq

-- Auxiliary lemma for ∀x∀z (x < x + Sz), by induction on z; no separate counterpart in the paper (formalization tool).
theorem prov_lt_addS_all :
    Prov [all (all (lt (.var 1) (add (.var 1) (succ (.var 0)))))] := by
  set K := lt (.var 1) (add (.var 1) (succ (.var 0)))
  -- base case: x < x + S0
  have hb : Prov (lt (.var 0) (add (.var 0) (succ .zero)) :: []) := by
    have hx : Prov (lt (.var 0) (succ (.var 0)) :: []) :=
      prov_imp_elim (ax_L2b _ _ _) (prov_or_intro (prov_mono (prov_refl (t := .var 0) (Δ := []))
        subs))
    refine prov_lt_of prov_refl ?_ hx
    exact prov_eq_trans (ax_Q4 _ _ _) (prov_congr_succ (ax_Q3 _ _))
  -- induction step: x < x + Sz ⊢ x < x + SSz
  have hs : Prov (neg K :: substS K :: ([] : List Formula).map shift) := by
    set Δ := [neg K]
    have h1 : Prov (lt (.var 1) (succ (add (.var 1) (succ (.var 0)))) :: Δ) :=
      prov_imp_elim (ax_L2b _ _ _) (prov_or_intro (prov_ax (by simp [Δ, K])))
    have h2 : Prov (lt (.var 1) (add (.var 1) (succ (succ (.var 0)))) :: Δ) :=
      prov_lt_of prov_refl (ax_Q4 _ _ _) h1
    exact prov_swap h2
  have hK : Prov [all K] := prov_ind K hb hs
  exact prov_all (Δ := []) (prov_nn hK)

#print axioms Describability.PAEquiv.prov_lt_addS_all

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem prov_lt_addS (s t : Term) (Δ : List Formula) : Prov (lt s (add s (succ t)) :: Δ) := by
  have h0 : Prov (all (all (lt (.var 1) (add (.var 1) (succ (.var 0))))) :: Δ) :=
    prov_mono prov_lt_addS_all subs
  have := prov_inst2 h0 s t
  simpa [Formula.sb] using this

#print axioms Describability.PAEquiv.prov_lt_addS

/-- No separate counterpart in the paper (needed for the agreement of the two axiomatizations of
PA): the <-definition is provable in the sequent calculus (by induction on y, from L1–L3). -/
theorem prov_ltDef : Prov [ltDef] := by
  set E := eq (add (.var 2) (succ (.var 0))) (.var 1)
  -- base case: x < 0 ↔ ∃z (x + Sz = 0)
  have hb : Prov (subst0 .zero ltBody :: []) := by
    show Prov (and (imp (lt (.var 0) .zero) (ex (eq (add (.var 1) (succ (.var 0))) .zero)))
      (imp (ex (eq (add (.var 1) (succ (.var 0))) .zero)) (lt (.var 0) .zero)) :: [])
    refine prov_and (prov_imp_intro (ax_L1 _ _)) (prov_imp_intro ?_)
    refine prov_all (Δ := [lt (.var 0) .zero]) ?_
    exact prov_neq_of (ax_Q4 _ _ _) prov_refl (ax_Q1 _ _)
  -- induction step
  have hs : Prov (neg ltBody :: substS ltBody :: ([] : List Formula).map shift) := by
    set ES := eq (add (.var 2) (succ (.var 0))) (succ (.var 1))
    set S1 := imp (lt (.var 1) (succ (.var 0))) (ex ES)
    set S2 := imp (ex ES) (lt (.var 1) (succ (.var 0)))
    have hS : substS ltBody = and S1 S2 := rfl
    rw [hS]
    -- S1: x < Sy → ∃z (x + Sz = Sy)
    have h1 : Prov (S1 :: [neg ltBody]) := by
      set Γ1 := [neg (lt (.var 1) (succ (.var 0))), ex ES, neg ltBody]
      have hor : Prov (Formula.or (lt (.var 1) (.var 0)) (eq (.var 1) (.var 0)) :: Γ1) :=
        prov_imp_elim (ax_L2a _ _ _) (prov_ax (by simp [Γ1]))
      have heq : Prov (neg (eq (.var 1) (.var 0)) :: Γ1) := by
        set Δe := neg (eq (.var 1) (.var 0)) :: Γ1
        have e : Prov (eq (add (.var 1) (succ .zero)) (succ (.var 0)) :: Δe) :=
          prov_eq_trans (ax_Q4 _ _ _) (prov_eq_trans (prov_congr_succ (ax_Q3 _ _))
            (prov_congr_succ (prov_ax (by simp [Δe]))))
        have hex : Prov (ex ES :: Δe) := prov_ex .zero e
        exact prov_mono hex (by intro x hx; simp only [List.mem_cons] at hx
                                rcases hx with rfl | hx
                                · simp [Δe, Γ1]
                                · simpa using hx)
      have hlt : Prov (neg (lt (.var 1) (.var 0)) :: Γ1) := by
        set Δl := neg (lt (.var 1) (.var 0)) :: Γ1
        refine prov_use_and1 (A := imp (lt (.var 1) (.var 0)) (ex E)) (B := imp (ex E)
          (lt (.var 1) (.var 0))) (by simp [Δl, Γ1, ltBody, iff, E]) ?_
        set Δl' := neg (imp (lt (.var 1) (.var 0)) (ex E)) :: Δl
        refine prov_use_imp (A := lt (.var 1) (.var 0)) (C := ex E) (Δ := Δl') (by simp [Δl']) (prov_ax (by simp [Δl', Δl])) ?_
        refine prov_all ?_
        set Δw := neg E :: Δl'.map shift
        have hmem : ex (eq (add (.var 3) (succ (.var 0))) (succ (.var 2))) ∈ Δw := by
          have : shift (ex ES) ∈ Δl'.map shift :=
            List.mem_map_of_mem (by simp [Δl', Δl, Γ1])
          exact List.mem_cons_of_mem _ this
        have e : Prov (eq (add (.var 2) (succ (succ (.var 0)))) (succ (.var 1)) :: Δw) :=
          prov_eq_trans (ax_Q4 _ _ _) (prov_congr_succ (prov_ax (by simp [Δw, E])))
        have hex : Prov (ex (eq (add (.var 3) (succ (.var 0))) (succ (.var 2))) :: Δw) :=
          prov_ex (succ (.var 0)) e
        exact prov_mono hex (by intro x hx; simp only [List.mem_cons] at hx
                                rcases hx with rfl | hx
                                · exact hmem
                                · simpa using hx)
      exact prov_imp_intro (prov_or_elim hor hlt heq)
    -- S2: ∃z (x + Sz = Sy) → x < Sy
    have h2 : Prov (S2 :: [neg ltBody]) := by
      refine prov_imp_intro (prov_all (Δ := [lt (.var 1) (succ (.var 0)), neg ltBody]) ?_)
      set Δ2 := neg ES :: [lt (.var 1) (succ (.var 0)), neg ltBody].map shift
      have hl : Prov (lt (.var 2) (succ (.var 1)) :: Δ2) :=
        prov_lt_of prov_refl (prov_eq_symm (prov_ax (by simp [Δ2, ES])))
          (prov_lt_addS (.var 2) (.var 0) Δ2)
      exact prov_mono hl (by intro x hx; simp only [List.mem_cons] at hx
                             rcases hx with rfl | hx
                             · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                             · simpa using hx)
    exact prov_swap (prov_and h1 h2)
  have hall : Prov [all ltBody] := prov_ind ltBody hb hs
  exact prov_all (Δ := []) (prov_nn hall)

#print axioms Describability.PAEquiv.prov_ltDef

/-! ## The (→) direction -/

/-- No separate counterpart in the paper; the (→) direction of the PA equivalence: every theorem
of Hilbert-style PA (also with free variables) is provable in the sequent calculus. -/
theorem prov_of_hprov {φ : Formula} (h : HProv φ) : Prov [φ] := by
  induction h with
  | prop h => exact prov_PAx h
  | allInst φ t => exact prov_allInst φ t
  | allImp ψ φ => exact prov_allImp ψ φ
  | exAll φ => exact prov_exAll φ
  | allEx φ => exact prov_allEx φ
  | refl t => exact prov_refl
  | leib s t φ => exact prov_leibAx s t φ
  | nonlog hm =>
    rcases List.mem_append.1 hm with hm | hm
    · exact prov_axm (List.mem_of_mem_take hm)
    · rw [List.mem_singleton] at hm
      subst hm
      exact prov_ltDef
  | ind φ => exact prov_indAx φ
  | mp _ _ ih1 ih2 => exact prov_imp_elim ih1 ih2
  | gen _ ih => exact prov_all (Δ := []) (prov_nn ih)

#print axioms Describability.PAEquiv.prov_of_hprov

end PAEquiv

end Describability
