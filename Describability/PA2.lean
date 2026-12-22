import Describability.PA1

/-!
# The derivation system of Peano arithmetic

**Language:** 0, S, +, ·, =, <, ¬, ∧, ∃ (the language of Section 4.4 of the paper).

**Calculus:** one-sided sequent calculus (Tait style). A sequent is a list Γ of formulas, meaning
the disjunction of the elements of Γ (the empty sequent is the contradiction). Free variables
are de Bruijn indices; in ∀-introduction the context is shifted, so no eigenvariable condition is
needed.

**Axioms of PA:**
* Q1–Q6: successor is injective, 0 is not a successor, the recursion equations of addition and
  multiplication;
* L1–L3: ¬(x < 0); x < Sy ↔ (x < y ∨ x = y); trichotomy;
* the induction scheme with parameters (as a rule).

This is a standard axiomatization of PA containing < as a primitive symbol; it is equivalent to
textbook Hilbert-style PA written with the axiom x < y ↔ ∃z (x + Sz = y) defining <: this is
proved in the files `PAEquiv1`–`PAEquiv5` (`PAEquiv.pa_equivalence`: for a closed sentence,
derivability in Hilbert-PA ⇔ derivability in the sequent calculus).

**Derivation:** a list of lines. Every line is a sequent, a rule number, the parameters of the
rule, and the premises, which must occur among the earlier lines. Checking the
correctness of a derivation is primitive recursive (`primrec_valid`), so provability is enumerable.
-/

namespace Describability

open Formula

namespace Formula

/-- ∀x φ (¬∃¬). -/
def all (φ : Formula) : Formula := neg (ex (neg φ))

/-- φ → ψ. -/
def imp (φ ψ : Formula) : Formula := Formula.or (neg φ) ψ

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_all (ρ : ℕ → ℕ) (φ : Formula) : Sat ρ (all φ) ↔ ∀ a, Sat (scons a ρ) φ := by
  simp [all]

#print axioms Describability.Formula.sat_all

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_imp (ρ : ℕ → ℕ) (φ ψ : Formula) : Sat ρ (imp φ ψ) ↔ (Sat ρ φ → Sat ρ ψ) := by
  simp [imp, Formula.or]

#print axioms Describability.Formula.sat_imp

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
@[simp] theorem tag_default : tag (default : Formula) = 0 := rfl

#print axioms Describability.Formula.tag_default

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem tag_eq_neg {φ : Formula} (h : tag φ = 2) : φ = neg (c1 φ) := by
  cases φ <;> simp_all

#print axioms Describability.Formula.tag_eq_neg

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem tag_eq_and {φ : Formula} (h : tag φ = 3) : φ = and (cL φ) (cR φ) := by
  cases φ <;> simp_all

#print axioms Describability.Formula.tag_eq_and

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem tag_eq_ex {φ : Formula} (h : tag φ = 4) : φ = ex (c1 φ) := by
  cases φ <;> simp_all

#print axioms Describability.Formula.tag_eq_ex

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem tag_eq_eq {φ : Formula} (h : tag φ = 0) : φ = eq (tL φ) (tR φ) := by
  cases φ <;> simp_all

#print axioms Describability.Formula.tag_eq_eq

end Formula

/-! ## Axioms of PA -/

section Ax
open Term

private abbrev v0 : Term := .var 0
private abbrev v1 : Term := .var 1

/-- The non-induction axioms of PA as closed sentences (x is variable 1, y is variable 0 under
∀∀). -/
def baseAx : List Formula :=
  [ all (neg (.eq (succ v0) zero)),                                          -- Q1
    all (all (imp (.eq (succ v1) (succ v0)) (.eq v1 v0))),                   -- Q2
    all (.eq (add v0 zero) v0),                                              -- Q3
    all (all (.eq (add v1 (succ v0)) (succ (add v1 v0)))),                   -- Q4
    all (.eq (mul v0 zero) zero),                                            -- Q5
    all (all (.eq (mul v1 (succ v0)) (add (mul v1 v0) v1))),                 -- Q6
    all (neg (.lt v0 zero)),                                                 -- L1
    all (all (imp (.lt v1 (succ v0)) (Formula.or (.lt v1 v0) (.eq v1 v0)))), -- L2a
    all (all (imp (Formula.or (.lt v1 v0) (.eq v1 v0)) (.lt v1 (succ v0)))), -- L2b
    all (all (Formula.or (.lt v1 v0) (Formula.or (.eq v1 v0) (.lt v0 v1)))) ] -- L3

end Ax

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem baseAx_true (ρ : ℕ → ℕ) : ∀ φ ∈ baseAx, Sat ρ φ := by
  simp only [baseAx, List.mem_cons, List.not_mem_nil, or_false]
  rintro φ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [Formula.or, Term.eval, scons, Nat.mul_succ] <;> omega

#print axioms Describability.baseAx_true

/-! ## Lines and rules -/

/-- A line: (sequent, rule, term parameter, formula parameter, 1st premise,
2nd premise). -/
abbrev Line := List Formula × ℕ × Term × Formula × List Formula × List Formula

namespace Line
def conc (L : Line) : List Formula := L.1
def rule (L : Line) : ℕ := L.2.1
def tm (L : Line) : Term := L.2.2.1
def fm (L : Line) : Formula := L.2.2.2.1
def p1 (L : Line) : List Formula := L.2.2.2.2.1
def p2 (L : Line) : List Formula := L.2.2.2.2.2
def hd (L : Line) : Formula := L.conc.headI
def tl (L : Line) : List Formula := L.conc.tail

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_conc : Primrec conc := Primrec.fst

#print axioms Describability.Line.primrec_conc
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_rule : Primrec rule := Primrec.fst.comp Primrec.snd

#print axioms Describability.Line.primrec_rule
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_tm : Primrec tm := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

#print axioms Describability.Line.primrec_tm
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_fm : Primrec fm :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

#print axioms Describability.Line.primrec_fm
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_p1 : Primrec p1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

#print axioms Describability.Line.primrec_p1
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_p2 : Primrec p2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

#print axioms Describability.Line.primrec_p2
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_hd : Primrec hd := Primrec.list_headI.comp primrec_conc

#print axioms Describability.Line.primrec_hd
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_tl : Primrec tl := Primrec.list_tail.comp primrec_conc

#print axioms Describability.Line.primrec_tl
end Line

/-- Membership in a list, Bool-valued. -/
def memB {α : Type*} [DecidableEq α] (a : α) (l : List α) : Bool := l.any fun b => decide (b = a)

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem memB_iff {α : Type*} [DecidableEq α] (a : α) (l : List α) : memB a l = true ↔ a ∈ l := by
  simp [memB]

#print axioms Describability.memB_iff

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_memB {α : Type*} [Primcodable α] [DecidableEq α] : Primrec₂ (@memB α _) :=
  Primrec.list_any Primrec.snd (Primrec.eq.decide.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂

#print axioms Describability.primrec_memB

open Line

def rAX (L : Line) : Bool := memB (neg L.hd) L.tl
def rWK (L : Line) : Bool := L.p1.all fun ψ => memB ψ L.conc
def rNN (L : Line) : Bool :=
  decide (tag L.hd = 2) && decide (tag (c1 L.hd) = 2) && decide (L.p1 = c1 (c1 L.hd) :: L.tl)
def rAND (L : Line) : Bool :=
  decide (tag L.hd = 3) && decide (L.p1 = cL L.hd :: L.tl) && decide (L.p2 = cR L.hd :: L.tl)
def rNAND (L : Line) : Bool :=
  decide (tag L.hd = 2) && decide (tag (c1 L.hd) = 3) &&
    decide (L.p1 = neg (cL (c1 L.hd)) :: neg (cR (c1 L.hd)) :: L.tl)
def rEX (L : Line) : Bool := decide (tag L.hd = 4) && decide (L.p1 = subst0 L.tm (c1 L.hd) :: L.tl)
def rALL (L : Line) : Bool :=
  decide (tag L.hd = 2) && decide (tag (c1 L.hd) = 4) &&
    decide (L.p1 = neg (c1 (c1 L.hd)) :: L.tl.map shift)
def rCUT (L : Line) : Bool := decide (L.p1 = L.fm :: L.conc) && decide (L.p2 = neg L.fm :: L.conc)
def rAXM (L : Line) : Bool := decide (0 < L.conc.length) && memB L.hd baseAx
def rREFL (L : Line) : Bool :=
  decide (0 < L.conc.length) && decide (tag L.hd = 0) && decide (tL L.hd = tR L.hd)
def rLEIB (L : Line) : Bool :=
  decide (tag L.hd = 2) && decide (tag (c1 L.hd) = 0) &&
    memB (neg (subst0 (tL (c1 L.hd)) L.fm)) L.conc && memB (subst0 (tR (c1 L.hd)) L.fm) L.conc
def rIND (L : Line) : Bool :=
  decide (tag L.hd = 2) && decide (tag (c1 L.hd) = 4) && decide (tag (c1 (c1 L.hd)) = 2) &&
    decide (L.p1 = subst0 .zero (c1 (c1 (c1 L.hd))) :: L.tl) &&
    decide (L.p2 = neg (c1 (c1 (c1 L.hd))) :: substS (c1 (c1 (c1 L.hd))) :: L.tl.map shift)

/-- The line is correct according to its own rule (apart from the presence of the premises). -/
def localOK (L : Line) : Bool :=
  [rAX L, rWK L, rNN L, rAND L, rNAND L, rEX L, rALL L, rCUT L, rAXM L, rREFL L, rLEIB L,
    rIND L].getD L.rule false

/-- Whether a first, resp. second premise is needed. -/
def need1 (r : ℕ) : Bool := !(decide (r = 0) || decide (r = 8) || decide (r = 9) || decide (r = 10))
def need2 (r : ℕ) : Bool := decide (r = 3) || decide (r = 7) || decide (r = 11)

/-- The line is correct if its premises are among the earlier sequents `cs`. -/
def lineOK (L : Line) (cs : List (List Formula)) : Bool :=
  localOK L && (!need1 L.rule || memB L.p1 cs) && (!need2 L.rule || memB L.p2 cs)

/-- Correct derivation. -/
def valid (p : List Line) : Bool :=
  (List.range p.length).all fun k => lineOK (p.getD k default) ((p.take k).map conc)

/-- PA ⊢ Γ: there is a correct derivation one of whose lines is Γ. -/
def Prov (Γ : List Formula) : Prop := ∃ p, valid p = true ∧ Γ ∈ p.map conc

/-! ## Primitive recursiveness -/

section PR
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
private theorem hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _

#print axioms Describability.hand
-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
private theorem hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _

#print axioms Describability.hor

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_localOK : Primrec localOK := by
  have hhd := primrec_hd; have htl := primrec_tl; have hp1 := primrec_p1; have hp2 := primrec_p2
  have htag : Primrec fun L : Line => tag L.hd := primrec_tag.comp hhd
  have hc1 : Primrec fun L : Line => c1 L.hd := primrec_c1.comp hhd
  have hc11 : Primrec fun L : Line => c1 (c1 L.hd) := primrec_c1.comp hc1
  have hc111 : Primrec fun L : Line => c1 (c1 (c1 L.hd)) := primrec_c1.comp hc11
  have hshift : Primrec fun L : Line => L.tl.map shift :=
    Primrec.list_map htl (primrec_shift.comp Primrec.snd).to₂
  have eqn : ∀ {f : Line → ℕ}, Primrec f → ∀ n, Primrec fun L => decide (f L = n) :=
    fun hf n => Primrec.eq.decide.comp hf (Primrec.const n)
  have cons := @Primrec.list_cons Formula _
  have h0 : Primrec rAX := primrec_memB.comp (primrec_neg.comp hhd) htl
  have h1 : Primrec rWK := Primrec.list_all hp1 (primrec_memB.comp Primrec.snd
    (primrec_conc.comp Primrec.fst)).to₂
  have h2 : Primrec rNN := hand.comp (hand.comp (eqn htag 2) (eqn (primrec_tag.comp hc1) 2))
    (Primrec.eq.decide.comp hp1 (cons.comp hc11 htl))
  have h3 : Primrec rAND := hand.comp (hand.comp (eqn htag 3)
    (Primrec.eq.decide.comp hp1 (cons.comp (primrec_cL.comp hhd) htl)))
    (Primrec.eq.decide.comp hp2 (cons.comp (primrec_cR.comp hhd) htl))
  have h4 : Primrec rNAND := hand.comp (hand.comp (eqn htag 2) (eqn (primrec_tag.comp hc1) 3))
    (Primrec.eq.decide.comp hp1 (cons.comp (primrec_neg.comp (primrec_cL.comp hc1))
      (cons.comp (primrec_neg.comp (primrec_cR.comp hc1)) htl)))
  have h5 : Primrec rEX := hand.comp (eqn htag 4)
    (Primrec.eq.decide.comp hp1 (cons.comp (primrec_subst0.comp primrec_tm hc1) htl))
  have h6 : Primrec rALL := hand.comp (hand.comp (eqn htag 2) (eqn (primrec_tag.comp hc1) 4))
    (Primrec.eq.decide.comp hp1 (cons.comp (primrec_neg.comp hc11) hshift))
  have h7 : Primrec rCUT := hand.comp
    (Primrec.eq.decide.comp hp1 (cons.comp primrec_fm primrec_conc))
    (Primrec.eq.decide.comp hp2 (cons.comp (primrec_neg.comp primrec_fm) primrec_conc))
  have h8 : Primrec rAXM := hand.comp
    (Primrec.nat_lt.decide.comp (Primrec.const 0) (Primrec.list_length.comp primrec_conc))
    (primrec_memB.comp hhd (Primrec.const baseAx))
  have h9 : Primrec rREFL := hand.comp (hand.comp
    (Primrec.nat_lt.decide.comp (Primrec.const 0) (Primrec.list_length.comp primrec_conc))
    (eqn htag 0)) (Primrec.eq.decide.comp (primrec_tL.comp hhd) (primrec_tR.comp hhd))
  have h10 : Primrec rLEIB := hand.comp (hand.comp (hand.comp (eqn htag 2)
    (eqn (primrec_tag.comp hc1) 0))
    (primrec_memB.comp (primrec_neg.comp (primrec_subst0.comp (primrec_tL.comp hc1) primrec_fm))
      primrec_conc))
    (primrec_memB.comp (primrec_subst0.comp (primrec_tR.comp hc1) primrec_fm) primrec_conc)
  have h11 : Primrec rIND := hand.comp (hand.comp (hand.comp (hand.comp (eqn htag 2)
    (eqn (primrec_tag.comp hc1) 4)) (eqn (primrec_tag.comp hc11) 2))
    (Primrec.eq.decide.comp hp1 (cons.comp (primrec_subst0.comp (Primrec.const Term.zero) hc111) htl)))
    (Primrec.eq.decide.comp hp2 (cons.comp (primrec_neg.comp hc111)
      (cons.comp (primrec_substS.comp hc111) hshift)))
  have bcons := @Primrec.list_cons Bool _
  exact (Primrec.list_getD false).comp
    (bcons.comp h0 <| bcons.comp h1 <| bcons.comp h2 <| bcons.comp h3 <| bcons.comp h4 <|
      bcons.comp h5 <| bcons.comp h6 <| bcons.comp h7 <| bcons.comp h8 <| bcons.comp h9 <|
      bcons.comp h10 <| bcons.comp h11 (Primrec.const [])) primrec_rule

#print axioms Describability.primrec_localOK

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_need1 : Primrec need1 :=
  Primrec.not.comp (hor.comp (hor.comp (hor.comp
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 0))
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 8)))
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 9)))
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 10)))

#print axioms Describability.primrec_need1

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_need2 : Primrec need2 :=
  hor.comp (hor.comp (Primrec.eq.decide.comp Primrec.id (Primrec.const 3))
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 7)))
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 11))

#print axioms Describability.primrec_need2

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_lineOK : Primrec₂ lineOK :=
  hand.comp (hand.comp (primrec_localOK.comp Primrec.fst)
    (hor.comp (Primrec.not.comp (primrec_need1.comp (primrec_rule.comp Primrec.fst)))
      (primrec_memB.comp (primrec_p1.comp Primrec.fst) Primrec.snd)))
    (hor.comp (Primrec.not.comp (primrec_need2.comp (primrec_rule.comp Primrec.fst)))
      (primrec_memB.comp (primrec_p2.comp Primrec.fst) Primrec.snd))

#print axioms Describability.primrec_lineOK

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem primrec_valid : Primrec valid :=
  Primrec.list_all (Primrec.list_range.comp Primrec.list_length)
    (primrec_lineOK.comp ((Primrec.list_getD default).comp Primrec.fst Primrec.snd)
      (Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst)
        (primrec_conc.comp Primrec.snd).to₂)).to₂

#print axioms Describability.primrec_valid

/-- The relation "p derives Γ" is primitive recursive, so provability is enumerable. -/
theorem primrec_provB : Primrec₂ fun (p : List Line) (Γ : List Formula) =>
    valid p && memB Γ (p.map conc) :=
  hand.comp (primrec_valid.comp Primrec.fst)
    (primrec_memB.comp Primrec.snd (Primrec.list_map Primrec.fst (primrec_conc.comp Primrec.snd).to₂))

#print axioms Describability.primrec_provB

end PR

/-! ## Concatenation of derivations -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem valid_iff (p : List Line) :
    valid p = true ↔ ∀ k (hk : k < p.length), lineOK p[k] ((p.take k).map conc) = true := by
  simp only [valid, List.all_eq_true, List.mem_range]
  constructor
  · intro h k hk
    have := h k hk
    rwa [List.getD_eq_getElem _ _ hk] at this
  · intro h k hk
    rw [List.getD_eq_getElem _ _ hk]
    exact h k hk

#print axioms Describability.valid_iff

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem lineOK_mono {L : Line} {cs cs' : List (List Formula)} (hs : ∀ x ∈ cs, x ∈ cs')
    (h : lineOK L cs = true) : lineOK L cs' = true := by
  simp only [lineOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', memB_iff] at h ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  exact ⟨⟨h0, h1.imp_right (hs _)⟩, h2.imp_right (hs _)⟩

#print axioms Describability.lineOK_mono

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem valid_append {p q : List Line} (hp : valid p = true) (hq : valid q = true) :
    valid (p ++ q) = true := by
  rw [valid_iff] at hp hq ⊢
  intro k hk
  by_cases hkp : k < p.length
  · rw [List.getElem_append_left hkp, List.take_append_of_le_length hkp.le]
    exact hp k hkp
  · have hk' : k - p.length < q.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega)]
    refine lineOK_mono (fun x hx => ?_) (hq _ hk')
    rw [List.take_append, List.map_append]
    simp only [List.take_of_length_le (show p.length ≤ k by omega)]
    exact List.mem_append_right _ hx

#print axioms Describability.valid_append

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem valid_snoc {p : List Line} {L : Line} (hp : valid p = true)
    (hL : lineOK L (p.map conc) = true) : valid (p ++ [L]) = true := by
  rw [valid_iff] at hp ⊢
  intro k hk
  by_cases hkp : k < p.length
  · rw [List.getElem_append_left hkp, List.take_append_of_le_length hkp.le]
    exact hp k hkp
  · have : k = p.length := by simp at hk; omega
    subst this
    simpa using hL

#print axioms Describability.valid_snoc

/-- Introducing a line: if the local condition of the line holds and the required premises
are provable, then the sequent of the line is provable too. -/
theorem prov_line (L : Line) (hloc : localOK L = true) (h1 : need1 L.rule = true → Prov L.p1)
    (h2 : need2 L.rule = true → Prov L.p2) : Prov L.conc := by
  obtain ⟨q1, hq1, hm1⟩ : ∃ q, valid q = true ∧ (need1 L.rule = true → L.p1 ∈ q.map conc) := by
    by_cases hn : need1 L.rule = true
    · obtain ⟨q, hq, hm⟩ := h1 hn; exact ⟨q, hq, fun _ => hm⟩
    · exact ⟨[], rfl, fun h => absurd h hn⟩
  obtain ⟨q2, hq2, hm2⟩ : ∃ q, valid q = true ∧ (need2 L.rule = true → L.p2 ∈ q.map conc) := by
    by_cases hn : need2 L.rule = true
    · obtain ⟨q, hq, hm⟩ := h2 hn; exact ⟨q, hq, fun _ => hm⟩
    · exact ⟨[], rfl, fun h => absurd h hn⟩
  refine ⟨q1 ++ q2 ++ [L], valid_snoc (valid_append hq1 hq2) ?_, by simp⟩
  simp only [lineOK, hloc, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    memB_iff, List.map_append, List.mem_append]
  refine ⟨?_, ?_⟩
  · cases hn : need1 L.rule
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hm1 hn))
  · cases hn : need2 L.rule
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hm2 hn))

#print axioms Describability.prov_line

/-! ## The rules as lemmas -/

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_ax {φ : Formula} {Δ : List Formula} (h : neg φ ∈ Δ) : Prov (φ :: Δ) :=
  prov_line ((φ :: Δ), 0, default, default, [], []) (by
    simp [localOK, Line.rule, rAX, Line.hd, Line.tl, Line.conc, memB_iff, h]) (by simp [need1, Line.rule])
    (by simp [need2, Line.rule])

#print axioms Describability.prov_ax

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_wk {Γ Δ : List Formula} (h : Prov Γ) (hs : ∀ ψ ∈ Γ, ψ ∈ Δ) : Prov Δ :=
  prov_line (Δ, 1, default, default, Γ, []) (by
    simpa [localOK, Line.rule, rWK, Line.p1, Line.conc, memB_iff] using hs) (fun _ => h)
    (by simp [need2, Line.rule])

#print axioms Describability.prov_wk

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_nn {φ : Formula} {Δ : List Formula} (h : Prov (φ :: Δ)) :
    Prov (neg (neg φ) :: Δ) :=
  prov_line ((neg (neg φ) :: Δ), 2, default, default, φ :: Δ, []) (by
    simp [localOK, Line.rule, rNN, Line.hd, Line.tl, Line.conc, Line.p1]) (fun _ => h)
    (by simp [need2, Line.rule])

#print axioms Describability.prov_nn

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_and {φ ψ : Formula} {Δ : List Formula} (h1 : Prov (φ :: Δ)) (h2 : Prov (ψ :: Δ)) :
    Prov (and φ ψ :: Δ) :=
  prov_line ((and φ ψ :: Δ), 3, default, default, φ :: Δ, ψ :: Δ) (by
    simp [localOK, Line.rule, rAND, Line.hd, Line.tl, Line.conc, Line.p1, Line.p2]) (fun _ => h1)
    (fun _ => h2)

#print axioms Describability.prov_and

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_nand {φ ψ : Formula} {Δ : List Formula} (h : Prov (neg φ :: neg ψ :: Δ)) :
    Prov (neg (and φ ψ) :: Δ) :=
  prov_line ((neg (and φ ψ) :: Δ), 4, default, default, neg φ :: neg ψ :: Δ, []) (by
    simp [localOK, Line.rule, rNAND, Line.hd, Line.tl, Line.conc, Line.p1]) (fun _ => h)
    (by simp [need2, Line.rule])

#print axioms Describability.prov_nand

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_ex {φ : Formula} {Δ : List Formula} (t : Term) (h : Prov (subst0 t φ :: Δ)) :
    Prov (ex φ :: Δ) :=
  prov_line ((ex φ :: Δ), 5, t, default, subst0 t φ :: Δ, []) (by
    simp [localOK, Line.rule, rEX, Line.hd, Line.tl, Line.conc, Line.p1, Line.tm]) (fun _ => h)
    (by simp [need2, Line.rule])

#print axioms Describability.prov_ex

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_all {φ : Formula} {Δ : List Formula} (h : Prov (neg φ :: Δ.map shift)) :
    Prov (neg (ex φ) :: Δ) :=
  prov_line ((neg (ex φ) :: Δ), 6, default, default, neg φ :: Δ.map shift, []) (by
    simp [localOK, Line.rule, rALL, Line.hd, Line.tl, Line.conc, Line.p1]) (fun _ => h)
    (by simp [need2, Line.rule])

#print axioms Describability.prov_all

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_cut {Γ : List Formula} (φ : Formula) (h1 : Prov (φ :: Γ)) (h2 : Prov (neg φ :: Γ)) :
    Prov Γ :=
  prov_line (Γ, 7, default, φ, φ :: Γ, neg φ :: Γ) (by
    simp [localOK, Line.rule, rCUT, Line.conc, Line.p1, Line.p2, Line.fm]) (fun _ => h1) (fun _ => h2)

#print axioms Describability.prov_cut

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_axm {φ : Formula} {Δ : List Formula} (h : φ ∈ baseAx) : Prov (φ :: Δ) :=
  prov_line ((φ :: Δ), 8, default, default, [], []) (by
    simp [localOK, Line.rule, rAXM, Line.hd, Line.conc, memB_iff, h]) (by simp [need1, Line.rule])
    (by simp [need2, Line.rule])

#print axioms Describability.prov_axm

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_refl {t : Term} {Δ : List Formula} : Prov (eq t t :: Δ) :=
  prov_line ((eq t t :: Δ), 9, default, default, [], []) (by
    simp [localOK, Line.rule, rREFL, Line.hd, Line.conc]) (by simp [need1, Line.rule])
    (by simp [need2, Line.rule])

#print axioms Describability.prov_refl

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_leib {s t : Term} {Δ : List Formula} (φ : Formula) (h1 : neg (subst0 s φ) ∈ Δ)
    (h2 : subst0 t φ ∈ Δ) : Prov (neg (eq s t) :: Δ) :=
  prov_line ((neg (eq s t) :: Δ), 10, default, φ, [], []) (by
    simp [localOK, Line.rule, rLEIB, Line.hd, Line.conc, Line.fm, memB_iff, h1, h2])
    (by simp [need1, Line.rule]) (by simp [need2, Line.rule])

#print axioms Describability.prov_leib

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem prov_ind {Δ : List Formula} (ψ : Formula) (h1 : Prov (subst0 .zero ψ :: Δ))
    (h2 : Prov (neg ψ :: substS ψ :: Δ.map shift)) : Prov (all ψ :: Δ) :=
  prov_line ((all ψ :: Δ), 11, default, default, subst0 .zero ψ :: Δ,
      neg ψ :: substS ψ :: Δ.map shift) (by
    simp [localOK, Line.rule, rIND, all, Line.hd, Line.tl, Line.conc, Line.p1, Line.p2]) (fun _ => h1)
    (fun _ => h2)

#print axioms Describability.prov_ind

/-! ## Soundness -/

/-- The sequent is true in the valuation ρ: some element of it is true. -/
def SatSeq (ρ : ℕ → ℕ) (Γ : List Formula) : Prop := ∃ φ ∈ Γ, Sat ρ φ

/-- The sequent is valid: true in every valuation. -/
def ValidSeq (Γ : List Formula) : Prop := ∀ ρ, SatSeq ρ Γ

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem conc_eq_cons {L : Line} (h : 0 < L.conc.length) : L.conc = L.hd :: L.tl := by
  simp only [Line.hd, Line.tl]
  cases hc : L.conc with
  | nil => simp [hc] at h
  | cons a l => rfl

#print axioms Describability.conc_eq_cons

-- Auxiliary lemma for the PA proof system (Proposition 12, row H4); no separate counterpart in the paper (formalization tool).
theorem localOK_sound (L : Line) (hloc : localOK L = true)
    (h1 : need1 L.rule = true → ValidSeq L.p1) (h2 : need2 L.rule = true → ValidSeq L.p2) :
    ValidSeq L.conc := by
  obtain ⟨Γ, r, t, φ, P1, P2⟩ := L
  simp only [Line.rule, Line.p1, Line.p2, Line.conc] at h1 h2 ⊢
  simp only [localOK, Line.rule] at hloc
  have nonempty : ∀ {ψ Δ}, Γ.headI = ψ → Γ.tail = Δ → 0 < Γ.length → Γ = ψ :: Δ := by
    intro ψ Δ h h' hl; cases Γ with
    | nil => simp at hl
    | cons a l => simp_all
  match r, hloc with
  | 0, hloc =>
    simp only [List.getD_cons_zero, rAX, memB_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc] at hloc
    intro ρ
    cases Γ with
    | nil => simp at hloc
    | cons ψ Δ =>
      by_cases hs : Sat ρ ψ
      · exact ⟨ψ, by simp, hs⟩
      · exact ⟨neg ψ, by simp_all, hs⟩
  | 1, hloc =>
    simp only [rWK, List.getD_cons_succ, List.getD_cons_zero, List.all_eq_true, memB_iff] at hloc
    simp only [Line.p1, Line.conc] at hloc
    intro ρ
    obtain ⟨ψ, hψ, hs⟩ := h1 (by simp [need1]) ρ
    exact ⟨ψ, hloc ψ hψ, hs⟩
  | 2, hloc =>
    simp only [rNN, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1] at hloc
    obtain ⟨⟨ht1, ht2⟩, hP⟩ := hloc
    have hΓ : Γ = neg (neg (c1 (c1 Γ.headI))) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht1
      | cons a l =>
        simp only [List.headI_cons, List.tail_cons] at ht1 ht2 ⊢
        rw [← tag_eq_neg ht2, ← tag_eq_neg ht1]
    intro ρ
    obtain ⟨ψ, hψ, hs⟩ := h1 (by simp [need1]) ρ
    rw [hP] at hψ
    rw [hΓ]
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact ⟨_, List.mem_cons_self .., by simpa using hs⟩
    · exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
  | 3, hloc =>
    simp only [rAND, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1, Line.p2] at hloc
    obtain ⟨⟨ht, hP1⟩, hP2⟩ := hloc
    have hΓ : Γ = and (cL Γ.headI) (cR Γ.headI) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht
      | cons a l => simp only [List.headI_cons, List.tail_cons] at ht ⊢; rw [← tag_eq_and ht]
    intro ρ
    obtain ⟨ψ1, hψ1, hs1⟩ := h1 (by simp [need1]) ρ
    obtain ⟨ψ2, hψ2, hs2⟩ := h2 (by simp [need2]) ρ
    rw [hP1] at hψ1; rw [hP2] at hψ2
    rw [hΓ]
    rcases List.mem_cons.1 hψ1 with rfl | hψ1
    · rcases List.mem_cons.1 hψ2 with rfl | hψ2
      · exact ⟨_, List.mem_cons_self .., by simp [hs1, hs2]⟩
      · exact ⟨ψ2, List.mem_cons_of_mem _ hψ2, hs2⟩
    · exact ⟨ψ1, List.mem_cons_of_mem _ hψ1, hs1⟩
  | 4, hloc =>
    simp only [rNAND, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1] at hloc
    obtain ⟨⟨ht1, ht2⟩, hP⟩ := hloc
    have hΓ : Γ = neg (and (cL (c1 Γ.headI)) (cR (c1 Γ.headI))) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht1
      | cons a l =>
        simp only [List.headI_cons, List.tail_cons] at ht1 ht2 ⊢
        rw [← tag_eq_and ht2, ← tag_eq_neg ht1]
    intro ρ
    obtain ⟨ψ, hψ, hs⟩ := h1 (by simp [need1]) ρ
    rw [hP] at hψ
    rw [hΓ]
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact ⟨_, List.mem_cons_self .., by
        simp only [sat_neg, sat_and] at hs ⊢; exact fun h => hs h.1⟩
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact ⟨_, List.mem_cons_self .., by
        simp only [sat_neg, sat_and] at hs ⊢; exact fun h => hs h.2⟩
    · exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
  | 5, hloc =>
    simp only [rEX, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1, Line.tm] at hloc
    obtain ⟨ht, hP⟩ := hloc
    have hΓ : Γ = ex (c1 Γ.headI) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht
      | cons a l => simp only [List.headI_cons, List.tail_cons] at ht ⊢; rw [← tag_eq_ex ht]
    intro ρ
    obtain ⟨ψ, hψ, hs⟩ := h1 (by simp [need1]) ρ
    rw [hP] at hψ
    rw [hΓ]
    rcases List.mem_cons.1 hψ with rfl | hψ
    · rw [sat_subst0] at hs
      exact ⟨_, List.mem_cons_self .., by simp only [sat_ex]; exact ⟨_, hs⟩⟩
    · exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
  | 6, hloc =>
    simp only [rALL, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1] at hloc
    obtain ⟨⟨ht1, ht2⟩, hP⟩ := hloc
    have hΓ : Γ = neg (ex (c1 (c1 Γ.headI))) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht1
      | cons a l =>
        simp only [List.headI_cons, List.tail_cons] at ht1 ht2 ⊢
        rw [← tag_eq_ex ht2, ← tag_eq_neg ht1]
    intro ρ
    rw [hΓ]
    by_cases hΔ : ∃ ψ ∈ Γ.tail, Sat ρ ψ
    · obtain ⟨ψ, hψ, hs⟩ := hΔ; exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      simp only [sat_neg, sat_ex, not_exists]
      intro a ha
      obtain ⟨ψ, hψ, hs⟩ := h1 (by simp [need1]) (scons a ρ)
      rw [hP] at hψ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact hs ha
      · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
        exact hΔ ⟨χ, hχ, (sat_shift_scons χ a ρ).1 hs⟩
  | 7, hloc =>
    simp only [rCUT, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.conc, Line.p1, Line.p2, Line.fm] at hloc
    obtain ⟨hP1, hP2⟩ := hloc
    intro ρ
    obtain ⟨ψ1, hψ1, hs1⟩ := h1 (by simp [need1]) ρ
    obtain ⟨ψ2, hψ2, hs2⟩ := h2 (by simp [need2]) ρ
    rw [hP1] at hψ1; rw [hP2] at hψ2
    rcases List.mem_cons.1 hψ1 with rfl | hψ1
    · rcases List.mem_cons.1 hψ2 with rfl | hψ2
      · exact absurd hs1 hs2
      · exact ⟨ψ2, hψ2, hs2⟩
    · exact ⟨ψ1, hψ1, hs1⟩
  | 8, hloc =>
    simp only [rAXM, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff, memB_iff] at hloc
    simp only [Line.hd, Line.conc] at hloc
    obtain ⟨hl, hm⟩ := hloc
    intro ρ
    exact ⟨Γ.headI, by cases Γ with | nil => simp at hl | cons a l => simp,
      baseAx_true ρ _ hm⟩
  | 9, hloc =>
    simp only [rREFL, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.conc] at hloc
    obtain ⟨⟨hl, ht⟩, he⟩ := hloc
    intro ρ
    refine ⟨Γ.headI, by cases Γ with | nil => simp at hl | cons a l => simp, ?_⟩
    rw [tag_eq_eq ht]
    simp [he]
  | 10, hloc =>
    simp only [rLEIB, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff, memB_iff] at hloc
    simp only [Line.hd, Line.conc, Line.fm] at hloc
    obtain ⟨⟨⟨ht1, ht2⟩, hm1⟩, hm2⟩ := hloc
    have hΓ : Γ.headI ∈ Γ := by cases Γ with | nil => simp at ht1 | cons a l => simp
    intro ρ
    have hh : Γ.headI = neg (eq (tL (c1 Γ.headI)) (tR (c1 Γ.headI))) := by
      conv_lhs => rw [tag_eq_neg ht1]
      rw [← tag_eq_eq ht2]
    by_cases he : (tL (c1 Γ.headI)).eval ρ = (tR (c1 Γ.headI)).eval ρ
    · by_cases hs : Sat ρ (subst0 (tL (c1 Γ.headI)) φ)
      · refine ⟨_, hm2, ?_⟩
        rw [sat_subst0] at hs ⊢; rwa [← he]
      · exact ⟨_, hm1, hs⟩
    · refine ⟨_, hΓ, ?_⟩
      rw [hh]; simpa using he
  | 11, hloc =>
    simp only [rIND, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1, Line.p2] at hloc
    obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, hP1⟩, hP2⟩ := hloc
    have hΓ : Γ = all (c1 (c1 (c1 Γ.headI))) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht1
      | cons a l =>
        simp only [List.headI_cons, List.tail_cons] at ht1 ht2 ht3 ⊢
        simp only [all]
        rw [← tag_eq_neg ht3, ← tag_eq_ex ht2, ← tag_eq_neg ht1]
    set ψ := c1 (c1 (c1 Γ.headI))
    intro ρ
    rw [hΓ]
    by_cases hΔ : ∃ χ ∈ Γ.tail, Sat ρ χ
    · obtain ⟨χ, hχ, hs⟩ := hΔ; exact ⟨χ, List.mem_cons_of_mem _ hχ, hs⟩
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      rw [sat_all]
      intro a
      induction a with
      | zero =>
        obtain ⟨χ, hχ, hs⟩ := h1 (by simp [need1]) ρ
        rw [hP1] at hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · rw [sat_subst0] at hs; simpa [Term.eval] using hs
        · exact absurd ⟨χ, hχ, hs⟩ hΔ
      | succ a ih =>
        obtain ⟨χ, hχ, hs⟩ := h2 (by simp [need2]) (scons a ρ)
        rw [hP2] at hχ
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact absurd ih hs
        rcases List.mem_cons.1 hχ with rfl | hχ
        · rw [sat_substS] at hs
          simpa [scons] using hs
        · obtain ⟨χ', hχ', rfl⟩ := List.mem_map.1 hχ
          exact absurd ⟨χ', hχ', (sat_shift_scons χ' a ρ).1 hs⟩ hΔ
  | n + 12, hloc => simp at hloc

#print axioms Describability.localOK_sound

/-- Soundness: every provable sequent is valid. -/
theorem prov_sound {Γ : List Formula} (h : Prov Γ) : ValidSeq Γ := by
  obtain ⟨p, hp, hΓ⟩ := h
  rw [valid_iff] at hp
  have key : ∀ k (hk : k < p.length), ValidSeq p[k].conc := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hok := hp k hk
      simp only [lineOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', memB_iff] at hok
      obtain ⟨⟨hloc, hm1⟩, hm2⟩ := hok
      have prem : ∀ P, P ∈ (p.take k).map conc → ValidSeq P := by
        intro P hP
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hP
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
        simp only [List.length_take] at hj
        rw [List.getElem_take]
        exact ih j (by omega) (by omega)
      refine localOK_sound _ hloc (fun hn => ?_) (fun hn => ?_)
      · rcases hm1 with h | h
        · simp [hn] at h
        · exact prem _ h
      · rcases hm2 with h | h
        · simp [hn] at h
        · exact prem _ h
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hΓ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL
  exact key k hk

#print axioms Describability.prov_sound

end Describability
