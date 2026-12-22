import Describability.Sigma1
import Describability.Prop12

/-!
# Lemma 11 and rows H1, H3 of Proposition 12 in the language of arithmetic

The Π₁ sentences: ∀x δ(x), where δ is a bounded (Δ₀) formula with a single free variable. The
enumeration ψₙ: ψₙ = ∀x δₙ(x), where δₙ is the formula with code n if it is Δ₀ and at most the
variable with index 0 is free in it; otherwise δₙ = (0 = 0).

* `lemma11a`: the set T of indices of the true Π₁ sentences is not decidable;
* `lemma11b`: the false ones have a finite counterexample that can be checked primitive
  recursively;
* `prop12_H1_arith`, `prop12_H3_arith`: rows H1 and H3 of Proposition 12, unconditionally.
-/

namespace Describability

open Formula

/-! ## Halting in Σ₁ form -/

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Term.fresh0_inst {t : Term} (h : t.Fresh0) (k m : ℕ) : (t.inst (k + 1) m).Fresh0 := by
  induction t with
  | zero => trivial
  | succ t ih => exact ih h
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | var i =>
    simp only [Term.inst]
    split_ifs with h1 h2
    · exact h
    · have : ∀ j, (Term.numeral j).Fresh0 := fun j => by
        induction j with
        | zero => trivial
        | succ j ih => exact ih
      exact this m
    · simp only [Term.Fresh0] at h ⊢; omega

#print axioms Describability.Term.fresh0_inst

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem IsD0.inst {φ : Formula} (h : IsD0 φ) (k m : ℕ) : IsD0 (φ.inst k m) := by
  induction h generalizing k with
  | eq a b => exact .eq _ _
  | lt a b => exact .lt _ _
  | neg _ ih => exact .neg (ih k)
  | and _ _ ihφ ihψ => exact .and (ihφ k) (ihψ k)
  | bex ht _ ih =>
    have h0 : (Term.var 0).inst (k + 1) m = .var 0 := by simp [Term.inst]
    simp only [Formula.inst, h0]
    exact .bex (Term.fresh0_inst ht k m) (ih (k + 1))

#print axioms Describability.IsD0.inst

/-- Halting in Σ₁ form: there is a Δ₀ formula D(W, e) such that the program with code e halts on
input 0 if and only if D(W, e) is true for some W. -/
theorem exists_haltD : ∃ D : Formula, IsD0 D ∧ D.ClosedBelow 2 ∧ ∀ c : Nat.Partrec.Code,
    ((c.eval 0).Dom ↔ ∃ W, Sat (scons W (scons (Encodable.encode c) ρ₀)) D) := by
  obtain ⟨δ, hd, hc, hm, hs⟩ := reprS_of_primrec' (Nat.Primrec'.prim_iff₂.2 primrec_haltStep)
  let r : ℕ → ℕ := fun j => if j = 0 then 2 else if j = 1 then 0 else if j = 2 then 3 else 1
  -- variables: 0 = W, 1 = e; s < W; z < 2; inside: 0 = z, 1 = s, 2 = W, 3 = e
  let D : Formula := .ex (.and (.lt (.var 0) (.var 1)) (.ex (.and (.lt (.var 0)
    (.succ (.succ .zero))) (.and (.eq (.var 0) (.succ .zero)) (δ.rename r)))))
  refine ⟨D, .bex (by simp [Term.Fresh0]) (.bex (by simp [Term.Fresh0])
    (.and (.eq _ _) (hd.rename _))), ?_, fun c => ?_⟩
  · simp only [cb_ex, cb_and, cb_eq, cb_lt, cbT_var, cbT_zero, cbT_succ, D]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, trivial⟩, ⟨by omega, trivial⟩,
      closedBelow_rename hc fun j hj => ?_⟩
    simp only [r]; split_ifs <;> omega
  · set e := Encodable.encode c
    have E : ∀ z s W, scons z (scons s (scons W (scons e ρ₀))) ∘ r =
        scons W (scons z (fun k => if k = 0 then e else s)) := by
      intro z s W
      funext j
      rcases j with _ | _ | _ | j <;> simp [r, scons]
    have hv : ∀ z s, envV (scons z (fun k => if k = 0 then e else s)) 2 =
        e ::ᵥ s ::ᵥ List.Vector.nil := fun z s => by
      apply List.Vector.ext
      intro k
      fin_cases k
      · simp [envV, scons]
      · simp [envV, scons]; rfl
    have hs' : ∀ s, (haltStep e s = 1 ↔
        ∃ w, Sat (scons w (scons 1 (fun k => if k = 0 then e else s))) δ) := fun s => by
      have := hs (scons 1 (fun k => if k = 0 then e else s))
      simp only [hv, scons, List.Vector.head_cons, List.Vector.tail_cons] at this
      rw [← this]; exact eq_comm
    rw [halts_iff]
    simp only [D, sat_ex, sat_and, sat_lt, sat_eq, sat_rename, E, Term.eval, scons]
    constructor
    · rintro ⟨s, hs1⟩
      obtain ⟨w, hw⟩ := (hs' s).1 hs1
      exact ⟨w + s + 1, s, by omega, 1, by omega, rfl, hm _ _ _ (by omega) hw⟩
    · rintro ⟨W, s, -, z, -, rfl, h⟩
      exact ⟨s, (hs' s).2 ⟨W, h⟩⟩

#print axioms Describability.exists_haltD

/-! ## Primitive recursive recognition and evaluation of Δ₀ formulas -/

/-- Assignment given by a list (every variable past the list is 0). -/
def envL (e : List ℕ) : ℕ → ℕ := fun i => e.getD i 0

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem envL_cons (a : ℕ) (e : List ℕ) : envL (a :: e) = scons a (envL e) := by
  funext i; cases i <;> rfl

#print axioms Describability.envL_cons

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem envL_single (x : ℕ) : envL [x] = scons x ρ₀ := by
  funext i; cases i <;> simp [envL, scons, ρ₀]

#print axioms Describability.envL_single

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Term.primrec_evalL : Primrec₂ fun (e : List ℕ) (t : Term) => t.eval (envL e) := by
  have hg : Primrec₂ fun (e : List ℕ) (p : Term × List ℕ) => some (sel5 (Term.tag p.1) 0
      (p.2.getD 0 0 + 1) (p.2.getD 0 0 + p.2.getD 1 0) (p.2.getD 0 0 * p.2.getD 1 0)
      (e.getD (Term.vidx p.1) 0)) := by
    have hL0 : Primrec fun p : List ℕ × (Term × List ℕ) => p.2.2.getD 0 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : List ℕ × (Term × List ℕ) => p.2.2.getD 1 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have hv : Primrec fun p : List ℕ × (Term × List ℕ) => p.1.getD (Term.vidx p.2.1) 0 :=
      (Primrec.list_getD 0).comp Primrec.fst (Term.primrec_vidx.comp (Primrec.fst.comp Primrec.snd))
    exact (Primrec.option_some.comp (primrec_sel5 (Term.primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const 0) (Primrec.succ.comp hL0) (Primrec.nat_add.comp hL0 hL1)
      (Primrec.nat_mul.comp hL0 hL1) hv)).to₂
  exact Term.primrec_rec _ hg (fun e t => by cases t <;> simp [Term.children, Term.eval, envL])

#print axioms Describability.Term.primrec_evalL

/-- Bool-valued version of `Fresh0`. -/
def Term.f0b : Term → Bool
  | .zero => true
  | .succ t => t.f0b
  | .add a b => a.f0b && b.f0b
  | .mul a b => a.f0b && b.f0b
  | .var i => !decide (i = 0)

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Term.f0b_iff (t : Term) : t.f0b = true ↔ t.Fresh0 := by
  induction t <;> simp [Term.f0b, Term.Fresh0, *]

#print axioms Describability.Term.f0b_iff

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Term.primrec_f0b : Primrec Term.f0b := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hg : Primrec₂ fun (_ : Unit) (p : Term × List Bool) => some (sel5 (Term.tag p.1) true
      (p.2.getD 0 false) (p.2.getD 0 false && p.2.getD 1 false)
      (p.2.getD 0 false && p.2.getD 1 false) (!decide (Term.vidx p.1 = 0))) := by
    have hL0 : Primrec fun p : Unit × (Term × List Bool) => p.2.2.getD 0 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun p : Unit × (Term × List Bool) => p.2.2.getD 1 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (Term.primrec_tag.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.const true) hL0 (hand.comp hL0 hL1) (hand.comp hL0 hL1)
      (Primrec.not.comp (Primrec.eq.decide.comp (Term.primrec_vidx.comp
        (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))))).to₂
  exact (Term.primrec_rec (fun (_ : Unit) t => t.f0b) hg (fun _ t => by
    cases t <;> simp [Term.children, Term.f0b])).comp (Primrec.const ()) Primrec.id

#print axioms Describability.Term.primrec_f0b

/-- Whether the part under ∃ has bounded-quantifier form: (x₀ < t) ∧ ψ. -/
def bexB : Formula → Bool
  | .and (.lt (.var 0) _) _ => true
  | _ => false

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem bexB_iff (φ : Formula) : bexB φ = true ↔ ∃ t ψ, φ = .and (.lt (.var 0) t) ψ := by
  cases φ with
  | and φ ψ =>
    cases φ with
    | lt a t =>
      cases a with
      | var i => cases i <;> simp [bexB]
      | _ => simp [bexB]
    | _ => simp [bexB]
  | _ => simp [bexB]

#print axioms Describability.bexB_iff

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem bexB_eq (φ : Formula) : bexB φ = (decide (tag φ = 3) && decide (tag (cL φ) = 1) &&
    decide (tL (cL φ) = .var 0)) := by
  cases φ with
  | and φ ψ =>
    cases φ with
    | lt a t =>
      cases a with
      | var i => cases i <;> simp [bexB]
      | _ => simp [bexB]
    | _ => simp [bexB]
  | _ => simp [bexB]

#print axioms Describability.bexB_eq

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_bexB : Primrec bexB := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  exact (hand.comp (hand.comp (Primrec.eq.decide.comp primrec_tag (Primrec.const 3))
      (Primrec.eq.decide.comp (primrec_tag.comp primrec_cL) (Primrec.const 1)))
      (Primrec.eq.decide.comp (primrec_tL.comp primrec_cL) (Primrec.const _))).of_eq
    fun φ => (bexB_eq φ).symm

#print axioms Describability.primrec_bexB

/-- Bool-valued recognition of being Δ₀. -/
def d0b : Formula → Bool
  | .eq _ _ => true
  | .lt _ _ => true
  | .neg φ => d0b φ
  | .and φ ψ => d0b φ && d0b ψ
  | .ex φ => bexB φ && (tR (cL φ)).f0b && d0b φ

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem isD0_of_d0b : ∀ {φ : Formula}, d0b φ = true → IsD0 φ
  | .eq _ _, _ => .eq _ _
  | .lt _ _, _ => .lt _ _
  | .neg _, h => .neg (isD0_of_d0b h)
  | .and _ _, h => by
    simp only [d0b, Bool.and_eq_true] at h
    exact .and (isD0_of_d0b h.1) (isD0_of_d0b h.2)
  | .ex φ, h => by
    simp only [d0b, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hφ := isD0_of_d0b h3
    obtain ⟨t, ψ, rfl⟩ := (bexB_iff φ).1 h1
    simp only [cL_and, tR_lt] at h2
    cases hφ with
    | and _ hψ => exact .bex ((Term.f0b_iff t).1 h2) hψ

#print axioms Describability.isD0_of_d0b

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem d0b_of_isD0 {φ : Formula} (h : IsD0 φ) : d0b φ = true := by
  induction h with
  | eq => rfl
  | lt => rfl
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 => simp [d0b, ih1, ih2]
  | bex ht _ ih => simp [d0b, bexB, ih, (Term.f0b_iff _).2 ht]

#print axioms Describability.d0b_of_isD0

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem d0b_iff (φ : Formula) : d0b φ = true ↔ IsD0 φ := ⟨isD0_of_d0b, d0b_of_isD0⟩

#print axioms Describability.d0b_iff

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_d0b : Primrec d0b := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hg : Primrec₂ fun (_ : Unit) (q : (Formula × ℕ) × List Bool) => some (sel5 (tag q.1.1)
      true true (q.2.getD 0 false) (q.2.getD 0 false && q.2.getD 1 false)
      (bexB (c1 q.1.1) && (tR (cL (c1 q.1.1))).f0b && q.2.getD 0 false)) := by
    have hφ : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hL0 : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.2.getD 0 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun q : Unit × ((Formula × ℕ) × List Bool) => q.2.2.getD 1 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ) (Primrec.const true)
      (Primrec.const true) hL0 (hand.comp hL0 hL1)
      (hand.comp (hand.comp (primrec_bexB.comp (primrec_c1.comp hφ))
        (Term.primrec_f0b.comp (primrec_tR.comp (primrec_cL.comp (primrec_c1.comp hφ))))) hL0))).to₂
  have := primrec_recK (fun (_ : Unit) p => d0b p.1) hg (fun _ p => by
    obtain ⟨φ, k⟩ := p
    cases φ <;> simp [childrenK, d0b])
  exact this.comp (Primrec.const ()) (Primrec.pair Primrec.id (Primrec.const 0))

#print axioms Describability.primrec_d0b

/-- Disjunction of a Bool list. -/
def orL (l : List Bool) : Bool := l.foldr (fun b s => b || s) false

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem orL_iff (l : List Bool) : orL l = true ↔ true ∈ l := by
  induction l with
  | nil => simp [orL]
  | cons b l ih => cases b <;> simp_all [orL]

#print axioms Describability.orL_iff

/-- Evaluation of Δ₀ formulas (on other formulas the value is irrelevant). -/
def ev : Formula → List ℕ → Bool
  | .eq a b, e => decide (a.eval (envL e) = b.eval (envL e))
  | .lt a b, e => decide (a.eval (envL e) < b.eval (envL e))
  | .neg φ, e => !ev φ e
  | .and φ ψ, e => ev φ e && ev ψ e
  | .ex (.and (.lt (.var 0) t) ψ), e =>
      orL ((List.range (t.eval (envL (0 :: e)))).map fun a => ev ψ (a :: e))
  | .ex _, _ => false

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem ev_ex (φ : Formula) (e : List ℕ) : ev (.ex φ) e = bif bexB φ then
    orL ((List.range ((tR (cL φ)).eval (envL (0 :: e)))).map fun a => ev (cR φ) (a :: e))
    else false := by
  cases φ with
  | and φ ψ =>
    cases φ with
    | lt a t =>
      cases a with
      | var i => cases i <;> simp [bexB, ev]
      | _ => simp [bexB, ev]
    | _ => simp [bexB, ev]
  | _ => simp [bexB, ev]

#print axioms Describability.ev_ex

/-- The children of the evaluator's recursion (for the bounded quantifier, all values below the
bound). -/
def chE (p : Formula × List ℕ) : List (Formula × List ℕ) :=
  sel5 (tag p.1) [] [] [(c1 p.1, p.2)] [(cL p.1, p.2), (cR p.1, p.2)]
    (bif bexB (c1 p.1) then (List.range ((tR (cL (c1 p.1))).eval (envL (0 :: p.2)))).map
      (fun a => (cR (c1 p.1), a :: p.2)) else [])

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_chE : Primrec chE := by
  have hφ : Primrec fun p : Formula × List ℕ => p.1 := Primrec.fst
  have he : Primrec fun p : Formula × List ℕ => p.2 := Primrec.snd
  have hsingle : ∀ {f : Formula × List ℕ → Formula × List ℕ}, Primrec f → Primrec fun p => [f p] :=
    fun h => Primrec.list_cons.comp h (Primrec.const [])
  have hb : Primrec fun p : Formula × List ℕ => (tR (cL (c1 p.1))).eval (envL (0 :: p.2)) :=
    Term.primrec_evalL.comp (Primrec.list_cons.comp (Primrec.const 0) he)
      (primrec_tR.comp (primrec_cL.comp (primrec_c1.comp hφ)))
  have hm : Primrec fun p : Formula × List ℕ => (List.range ((tR (cL (c1 p.1))).eval
      (envL (0 :: p.2)))).map (fun a => (cR (c1 p.1), a :: p.2)) :=
    Primrec.list_map (Primrec.list_range.comp hb)
      (Primrec.pair (primrec_cR.comp (primrec_c1.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
  exact primrec_sel5 (primrec_tag.comp hφ) (Primrec.const []) (Primrec.const [])
    (hsingle (Primrec.pair (primrec_c1.comp hφ) he))
    (Primrec.list_cons.comp (Primrec.pair (primrec_cL.comp hφ) he)
      (hsingle (Primrec.pair (primrec_cR.comp hφ) he)))
    (Primrec.cond (primrec_bexB.comp (primrec_c1.comp hφ)) hm (Primrec.const []))

#print axioms Describability.primrec_chE

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem enc_lt_of_mem_chE {p q : Formula × List ℕ} (h : q ∈ chE p) : enc q.1 < enc p.1 := by
  obtain ⟨φ, e⟩ := p
  cases φ with
  | eq _ _ => simp [chE] at h
  | lt _ _ => simp [chE] at h
  | neg φ => simp [chE] at h; subst h; simp [enc]; omega
  | and φ ψ =>
    simp [chE] at h
    have := Nat.left_le_pair (enc φ) (enc ψ)
    have := Nat.right_le_pair (enc φ) (enc ψ)
    rcases h with rfl | rfl <;> simp only [enc] <;> omega
  | ex φ =>
    simp only [chE, tag_ex, sel5_4, c1_ex] at h
    cases hb : bexB φ with
    | false => simp [hb] at h
    | true =>
      obtain ⟨t, ψ, rfl⟩ := (bexB_iff _).1 hb
      simp only [hb, Bool.cond_true, List.mem_map, List.mem_range, cR_and] at h
      obtain ⟨a, -, rfl⟩ := h
      have := Nat.right_le_pair (enc (Formula.lt (.var 0) t)) (enc ψ)
      simp only [enc] at this ⊢; omega

#print axioms Describability.enc_lt_of_mem_chE

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_ev : Primrec fun p : Formula × List ℕ => ev p.1 p.2 := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hg : Primrec₂ fun (_ : Unit) (q : (Formula × List ℕ) × List Bool) => some (sel5
      (tag q.1.1) (decide ((tL q.1.1).eval (envL q.1.2) = (tR q.1.1).eval (envL q.1.2)))
      (decide ((tL q.1.1).eval (envL q.1.2) < (tR q.1.1).eval (envL q.1.2)))
      (!q.2.getD 0 false) (q.2.getD 0 false && q.2.getD 1 false) (orL q.2)) := by
    have hφ : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have he : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hL0 : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => q.2.2.getD 0 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hL1 : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => q.2.2.getD 1 false :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have hl : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => (tL q.2.1.1).eval
        (envL q.2.1.2) := Term.primrec_evalL.comp he (primrec_tL.comp hφ)
    have hr : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => (tR q.2.1.1).eval
        (envL q.2.1.2) := Term.primrec_evalL.comp he (primrec_tR.comp hφ)
    have hor : Primrec fun q : Unit × ((Formula × List ℕ) × List Bool) => orL q.2.2 :=
      Primrec.list_foldr (Primrec.snd.comp Primrec.snd) (Primrec.const false)
        ((Primrec.dom_bool₂ (fun a b : Bool => a || b)).comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    exact (Primrec.option_some.comp (primrec_sel5 (primrec_tag.comp hφ)
      (Primrec.eq.decide.comp hl hr) (Primrec.nat_lt.decide.comp hl hr)
      (Primrec.not.comp hL0) (hand.comp hL0 hL1) hor)).to₂
  have := Primrec.nat_omega_rec (fun (_ : Unit) (p : Formula × List ℕ) => ev p.1 p.2)
    (m := fun _ p => enc p.1) (l := fun _ p => chE p)
    (primrec_enc.comp (Primrec.fst.comp Primrec.snd)).to₂ (primrec_chE.comp Primrec.snd).to₂ hg
    (fun _ _ _ h => enc_lt_of_mem_chE h) (fun _ p => by
      obtain ⟨φ, e⟩ := p
      cases φ with
      | eq a b => simp [chE, ev]
      | lt a b => simp [chE, ev]
      | neg φ => simp [chE, ev]
      | and φ ψ => simp [chE, ev]
      | ex φ =>
        rw [ev_ex]
        cases hb : bexB φ with
        | false => simp [chE, hb, orL]
        | true => simp [chE, hb, List.map_map, Function.comp_def])
  exact this.comp (Primrec.const ()) Primrec.id

#print axioms Describability.primrec_ev

/-- The evaluator is correct on Δ₀ formulas. -/
theorem ev_iff {φ : Formula} (h : IsD0 φ) : ∀ e, ev φ e = true ↔ Sat (envL e) φ := by
  induction h with
  | eq a b => intro e; simp [ev]
  | lt a b => intro e; simp [ev]
  | neg _ ih => intro e; rw [sat_neg, ← ih e]; simp [ev]
  | and _ _ ih1 ih2 => intro e; simp [ev, ih1, ih2]
  | bex ht _ ih =>
    intro e
    rw [sat_bex ht]
    simp only [ev, orL_iff, List.mem_map, List.mem_range, envL_cons]
    constructor
    · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rw [← envL_cons, ← ih]; exact h⟩
    · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rw [← envL_cons, ← ih] at h; exact h⟩

#print axioms Describability.ev_iff

/-! ## The enumeration of Π₁ sentences -/

/-- The code n is "good": a Δ₀ formula in which at most the variable with index 0 is free. -/
def goodB (n : ℕ) : Bool := d0b (Formula.dec n) && Formula.cb 1 (Formula.dec n)

/-- δₙ: the formula with code n if it is good, otherwise the formula 0 = 0. -/
def delta (n : ℕ) : Formula := bif goodB n then Formula.dec n else tt

/-- ψₙ = ∀x δₙ(x) (∀ is written as ¬∃¬). -/
def psi (n : ℕ) : Formula := .neg (.ex (.neg (delta n)))

/-- "x is a counterexample to ψₙ": δₙ(x) is false. -/
def Rpi (n x : ℕ) : Bool := !ev (delta n) [x]

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem delta_good (n : ℕ) : IsD0 (delta n) ∧ (delta n).ClosedBelow 1 := by
  unfold delta
  cases hg : goodB n with
  | false =>
    show IsD0 tt ∧ tt.ClosedBelow 1
    exact ⟨.eq _ _, by decide⟩
  | true =>
    simp only [goodB, Bool.and_eq_true, d0b_iff, Formula.cb_iff] at hg
    exact hg

#print axioms Describability.delta_good

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem psi_closed (n : ℕ) : (psi n).ClosedBelow 0 := (delta_good n).2

#print axioms Describability.psi_closed

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem sat_psi (n : ℕ) (ρ : ℕ → ℕ) : Sat ρ (psi n) ↔ ∀ x, Sat (scons x ρ) (delta n) := by
  simp [psi]

#print axioms Describability.sat_psi

/-- Every Π₁ sentence (∀x δ, δ Δ₀, at most x free) occurs in the enumeration. -/
theorem psi_enc {δ : Formula} (hd : IsD0 δ) (hc : δ.ClosedBelow 1) :
    psi (enc δ) = .neg (.ex (.neg δ)) := by
  have : goodB (enc δ) = true := by
    simp [goodB, dec_enc, d0b_of_isD0 hd, (Formula.cb_iff 1 δ).2 hc]
  simp [psi, delta, this, dec_enc]

#print axioms Describability.psi_enc

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_delta : Primrec delta := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hgood : Primrec goodB :=
    hand.comp (primrec_d0b.comp primrec_dec)
      (primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 1)))
  exact Primrec.cond hgood primrec_dec (Primrec.const tt)

#print axioms Describability.primrec_delta

-- Auxiliary lemma for Lemma 11 and rows H1, H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_Rpi : Primrec₂ Rpi :=
  Primrec.not.comp (primrec_ev.comp (Primrec.pair (primrec_delta.comp Primrec.fst)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))

#print axioms Describability.primrec_Rpi

/-- T is exactly the set of indices of the true sentences ψₙ. -/
theorem mem_Tset_iff (n : ℕ) : n ∈ CantorSpace.Tset Rpi ↔ Sat ρ₀ (psi n) := by
  rw [sat_psi]
  simp only [CantorSpace.Tset, Set.mem_ofPred_eq, Rpi, Bool.not_eq_false',
    ev_iff (delta_good n).1, envL_single]

#print axioms Describability.mem_Tset_iff

/-- In the paper: Lemma 11, first claim. T is not decidable. -/
theorem lemma11a : ¬ ComputablePred (· ∈ CantorSpace.Tset Rpi) := by
  obtain ⟨D, hD, hc, hs⟩ := exists_haltD
  rintro ⟨_, hT⟩
  have key : ∀ c : Nat.Partrec.Code,
      enc ((Formula.neg D).inst 1 (Encodable.encode c)) ∈ CantorSpace.Tset Rpi ↔
        ¬ (c.eval 0).Dom := by
    intro c
    set m := Encodable.encode c
    have hgood : goodB (enc ((Formula.neg D).inst 1 m)) = true := by
      simp only [goodB, dec_enc, Bool.and_eq_true, d0b_iff, Formula.cb_iff]
      exact ⟨(IsD0.neg hD).inst 1 m, closedBelow_inst (k := 1) m hc⟩
    rw [mem_Tset_iff, sat_psi, hs c]
    simp only [delta, hgood, Bool.cond_true, dec_enc, sat_inst, sat_neg, not_exists]
    have : ∀ W, insertAt 1 m (scons W ρ₀) = scons W (scons m ρ₀) := fun W => by
      rw [insertAt_succ_scons, insertAt_zero]
    simp only [this]
    rfl
  apply ComputablePred.halting_problem 0
  classical
  have hf : Computable fun c : Nat.Partrec.Code => enc ((Formula.neg D).inst 1 (Encodable.encode c)) :=
    (primrec_enc.comp (primrec_inst.comp Primrec.encode (Primrec.const (Formula.neg D, 1)))).to_comp
  refine ⟨inferInstance, (Primrec.not.to_comp.comp (hT.comp hf)).of_eq fun c => ?_⟩
  simp [key c]

#print axioms Describability.lemma11a

/-- In the paper: Lemma 11, second claim: a false Π₁ sentence has a finite counterexample that can
be checked primitive recursively. -/
theorem lemma11b (n : ℕ) : ¬ Sat ρ₀ (psi n) ↔ ∃ x, Rpi n x = true := by
  rw [← mem_Tset_iff]
  simp [CantorSpace.Tset]

#print axioms Describability.lemma11b

/-- In the paper: Proposition 12, row H1 with the concrete Π₁ enumeration. -/
theorem prop12_H1_arith :
    ¬ CantorSpace.ExcludesMachines (CantorSpace.H1 Rpi) ∧ CantorSpace.EffSurelyRefutable (CantorSpace.H1 Rpi) ∧
      CantorSpace.EffLimitRefutable (CantorSpace.H1 Rpi) ∧ CantorSpace.EffLimitVerifiable (CantorSpace.H1 Rpi) :=
  CantorSpace.prop12_H1 Rpi primrec_Rpi

#print axioms Describability.prop12_H1_arith

/-- In the paper: Proposition 12, row H3, now unconditionally. -/
theorem prop12_H3_arith :
    CantorSpace.ExcludesMachines (CantorSpace.H3 Rpi) ∧ ¬ CantorSpace.EffSurelyRefutable (CantorSpace.H3 Rpi) ∧
      CantorSpace.EffLimitRefutable (CantorSpace.H3 Rpi) ∧ ¬ CantorSpace.EffLimitVerifiable (CantorSpace.H3 Rpi) :=
  CantorSpace.prop12_H3 Rpi primrec_Rpi lemma11a

#print axioms Describability.prop12_H3_arith

end Describability
