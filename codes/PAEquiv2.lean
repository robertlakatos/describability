import Describability.PAEquiv1

/-!
# Equivalence of the PA calculus and textbook PA — part 2: Hilbert-style PA

**The chosen form of "textbook PA"** (`HProv φ`: Hilbert-style PA proves φ; formulas may contain
free variables, with de Bruijn indices, in the same language):

* *Language:* 0, S, +, ·, =, <; ¬, ∧, ∃ (the same `Formula`/`Term` language). Abbreviations
  (those of `PA2.lean`): φ → ψ := ¬φ ∨ ψ (`imp`), ∀x φ := ¬∃x¬φ (`all`), φ ↔ ψ := (φ → ψ) ∧ (ψ → φ).
* *Propositional axioms:* Łukasiewicz A1–A3 and the ∧-schemas (K1–K3), see `PAEquiv1.lean`.
* *Quantifier axioms* (Mendelson/Enderton):
  - ∀x φ → φ[t/x] (de Bruijn substitution does not allow variable capture);
  - ∀x (ψ → φ) → (ψ → ∀x φ), if x is not free in ψ — in de Bruijn form: `shift ψ` stands
    under the quantifier instead of ψ;
  - since in the language ∃ is primitive and ∀ is the abbreviation, the axiom defining ∃:
    ∃x φ → ¬∀x¬φ and ¬∀x¬φ → ∃x φ.
* *Equality axioms:* t = t (for every term t), and the Leibniz schema
  s = t → (φ[s/x] → φ[t/x]).
* *Non-logical axioms:* Q1–Q6 (literally the first six elements of `baseAx`); the definition
  of <, ∀x∀y (x < y ↔ ∃z (x + Sz = y)); the induction schema with parameters:
  φ(0) ∧ ∀x (φ(x) → φ(Sx)) → ∀x φ(x), where the further free variables of φ are parameters
  (because of the Gen rule free variables are understood universally, so this is equivalent to
  the schema written with universal closures).
* *Rules:* modus ponens and generalization (⊢ φ ⇒ ⊢ ∀x φ, where x is the variable with index 0).

The file further contains: the translation of sequents (Γ ↦ ⋁Γ), an induction principle for
`Prov` (on the rows of derivations), and the fact that the translation preserves every sequent
rule; i.e. `Prov Γ → HProv (⋁Γ)`, provided that the elements of `baseAx` are Hilbert-provable
(L1–L3 are derived from the definition of < in part 3).
-/

namespace Describability

namespace PAEquiv

open Formula Term

/-! ## Hilbert-style PA -/

/-- φ ↔ ψ := (φ → ψ) ∧ (ψ → φ). -/
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)

/-- The definition of <: ∀x∀y (x < y ↔ ∃z (x + Sz = y)) (x = variable 1, y = variable 0 under
the ∀∀; under the ∃, z = 0, y = 1, x = 2). -/
def ltDef : Formula :=
  all (all (iff (lt (var 1) (var 0)) (ex (eq (add (var 2) (succ (var 0))) (var 1)))))

/-- The non-logical axioms of textbook PA: Q1–Q6 (the first six elements of `baseAx`) and the
definition of <. -/
def hAx : List Formula := baseAx.take 6 ++ [ltDef]

/-- Hilbert-style PA: ⊢ φ. -/
inductive HProv : Formula → Prop
  | prop {φ : Formula} : PAx φ → HProv φ
  | allInst (φ : Formula) (t : Term) : HProv (imp (all φ) (subst0 t φ))
  | allImp (ψ φ : Formula) : HProv (imp (all (imp (shift ψ) φ)) (imp ψ (all φ)))
  | exAll (φ : Formula) : HProv (imp (ex φ) (neg (all (neg φ))))
  | allEx (φ : Formula) : HProv (imp (neg (all (neg φ))) (ex φ))
  | refl (t : Term) : HProv (eq t t)
  | leib (s t : Term) (φ : Formula) : HProv (imp (eq s t) (imp (subst0 s φ) (subst0 t φ)))
  | nonlog {φ : Formula} : φ ∈ hAx → HProv φ
  | ind (φ : Formula) :
      HProv (imp (and (subst0 .zero φ) (all (imp φ (substS φ)))) (all φ))
  | mp {φ ψ : Formula} : HProv (imp φ ψ) → HProv φ → HProv ψ
  | gen {φ : Formula} : HProv φ → HProv (all φ)

/-! ## Tautological inference in the Hilbert system -/

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hprov_of_pder {As : List Formula} {B : Formula} (h : PDer As B)
    (hA : ∀ A ∈ As, HProv A) : HProv B := by
  induction h with
  | hyp hm => exact hA _ hm
  | ax ha => exact HProv.prop ha
  | mp _ _ ih1 ih2 => exact HProv.mp ih1 ih2

#print axioms Describability.PAEquiv.hprov_of_pder

-- Auxiliary lemma (tautological inference); no separate counterpart in the paper (formalization tool).
theorem htaut {As : List Formula} {B : Formula}
    (h : ∀ v, (∀ A ∈ As, tv v A = true) → tv v B = true) (hA : ∀ A ∈ As, HProv A) : HProv B :=
  hprov_of_pder (pder_tautCons h) hA

#print axioms Describability.PAEquiv.htaut

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem htaut0 {B : Formula} (h : ∀ v, tv v B = true) : HProv B :=
  htaut (As := []) (fun v _ => h v) (by simp)

#print axioms Describability.PAEquiv.htaut0

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem htaut1 {A B : Formula} (h : ∀ v, tv v A = true → tv v B = true) (hA : HProv A) :
    HProv B :=
  htaut (As := [A]) (fun v hv => h v (hv A (by simp))) (by simpa using hA)

#print axioms Describability.PAEquiv.htaut1

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem htaut2 {A₁ A₂ B : Formula} (h : ∀ v, tv v A₁ = true → tv v A₂ = true → tv v B = true)
    (h₁ : HProv A₁) (h₂ : HProv A₂) : HProv B :=
  htaut (As := [A₁, A₂]) (fun v hv => h v (hv _ (by simp)) (hv _ (by simp)))
    (by simp [h₁, h₂])

#print axioms Describability.PAEquiv.htaut2

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem htaut3 {A₁ A₂ A₃ B : Formula}
    (h : ∀ v, tv v A₁ = true → tv v A₂ = true → tv v A₃ = true → tv v B = true)
    (h₁ : HProv A₁) (h₂ : HProv A₂) (h₃ : HProv A₃) : HProv B :=
  htaut (As := [A₁, A₂, A₃]) (fun v hv => h v (hv _ (by simp)) (hv _ (by simp)) (hv _ (by simp)))
    (by simp [h₁, h₂, h₃])

#print axioms Describability.PAEquiv.htaut3

/-! ## Translation of sequents -/

/-- The contradiction: 0 = 0 ∧ ¬(0 = 0). -/
def bot : Formula := and (eq .zero .zero) (neg (eq .zero .zero))

/-- The disjunction of a sequent (list of formulas); that of the empty sequent is the
contradiction. -/
def disj : List Formula → Formula
  | [] => bot
  | φ :: Γ => Formula.or φ (disj Γ)

/-- Hilbert-provability of a sequent: ⊢ ⋁Γ. -/
def HS (Γ : List Formula) : Prop := HProv (disj Γ)

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_bot (v : Formula → Bool) : tv v bot = false := by
  simp [bot]

#print axioms Describability.PAEquiv.tv_bot

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_disj_cons (v : Formula → Bool) (φ : Formula) (Γ : List Formula) :
    tv v (disj (φ :: Γ)) = (tv v φ || tv v (disj Γ)) := by
  simp [disj]

#print axioms Describability.PAEquiv.tv_disj_cons

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_disj_nil (v : Formula → Bool) : tv v (disj []) = false := by
  simp [disj]

#print axioms Describability.PAEquiv.tv_disj_nil

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem shift_neg (φ : Formula) : shift (neg φ) = neg (shift φ) := rfl

#print axioms Describability.PAEquiv.shift_neg

/-- Closing propositional goals about Bool expressions. -/
macro "pa_btauto" : tactic =>
  `(tactic| (intro v; simp only [tv_or, tv_imp, tv_neg, tv_and, iff, tv_disj_cons, tv_disj_nil,
      shift_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, Bool.false_eq_true, or_false] at *; tauto))

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem tv_disj (v : Formula → Bool) (Γ : List Formula) :
    tv v (disj Γ) = true ↔ ∃ φ ∈ Γ, tv v φ = true := by
  induction Γ with
  | nil => simp [disj]
  | cons φ Γ ih => simp [ih]

#print axioms Describability.PAEquiv.tv_disj

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem shift_disj (Γ : List Formula) : shift (disj Γ) = disj (Γ.map shift) := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
    simp only [disj, List.map_cons, ← ih]
    rfl

#print axioms Describability.PAEquiv.shift_disj

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_single_iff (φ : Formula) : HS [φ] ↔ HProv φ := by
  constructor
  · intro h; exact htaut1 (by pa_btauto) h
  · intro h; exact htaut1 (A := φ) (B := disj [φ]) (by intro v; simp) h

#print axioms Describability.PAEquiv.hs_single_iff

/-! ## The sequent rules in the Hilbert system -/

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_ax {φ : Formula} {Δ : List Formula} (h : neg φ ∈ Δ) : HS (φ :: Δ) := by
  refine htaut0 (fun v => ?_)
  rw [tv_disj_cons]
  cases hv : tv v φ
  · simp only [Bool.false_or]
    exact (tv_disj v Δ).2 ⟨neg φ, h, by simp [hv]⟩
  · rfl

#print axioms Describability.PAEquiv.hs_ax

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_wk {Γ Δ : List Formula} (h : HS Γ) (hs : ∀ ψ ∈ Γ, ψ ∈ Δ) : HS Δ := by
  refine htaut1 (fun v hv => ?_) h
  obtain ⟨ψ, hψ, ht⟩ := (tv_disj v Γ).1 hv
  exact (tv_disj v Δ).2 ⟨ψ, hs ψ hψ, ht⟩

#print axioms Describability.PAEquiv.hs_wk

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_nn {φ : Formula} {Δ : List Formula} (h : HS (φ :: Δ)) : HS (neg (neg φ) :: Δ) :=
  htaut1 (by pa_btauto) h

#print axioms Describability.PAEquiv.hs_nn

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_and {φ ψ : Formula} {Δ : List Formula} (h1 : HS (φ :: Δ)) (h2 : HS (ψ :: Δ)) :
    HS (and φ ψ :: Δ) :=
  htaut2 (by pa_btauto) h1 h2

#print axioms Describability.PAEquiv.hs_and

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_nand {φ ψ : Formula} {Δ : List Formula} (h : HS (neg φ :: neg ψ :: Δ)) :
    HS (neg (and φ ψ) :: Δ) :=
  htaut1 (by pa_btauto) h

#print axioms Describability.PAEquiv.hs_nand

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_cut {Γ : List Formula} (φ : Formula) (h1 : HS (φ :: Γ)) (h2 : HS (neg φ :: Γ)) :
    HS Γ :=
  htaut2 (by pa_btauto) h1 h2

#print axioms Describability.PAEquiv.hs_cut

-- Auxiliary lemma (φ[t/x] → ∃x φ in the Hilbert system); no separate counterpart in the paper (formalization tool).
theorem hprov_exIntro (φ : Formula) (t : Term) : HProv (imp (subst0 t φ) (ex φ)) :=
  htaut2 (A₁ := imp (all (neg φ)) (neg (subst0 t φ))) (by pa_btauto) (HProv.allInst (neg φ) t)
    (HProv.allEx φ)

#print axioms Describability.PAEquiv.hprov_exIntro

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_ex {φ : Formula} {Δ : List Formula} (t : Term) (h : HS (subst0 t φ :: Δ)) :
    HS (ex φ :: Δ) :=
  htaut2 (by pa_btauto) h (hprov_exIntro φ t)

#print axioms Describability.PAEquiv.hs_ex

-- Auxiliary lemma (∀-introduction with a shifted context); no separate counterpart in the paper (formalization tool).
theorem hprov_allIntro {φ D : Formula} (h : HProv (imp (shift D) φ)) : HProv (imp D (all φ)) :=
  HProv.mp (HProv.allImp D φ) (HProv.gen h)

#print axioms Describability.PAEquiv.hprov_allIntro

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_all {φ : Formula} {Δ : List Formula} (h : HS (neg φ :: Δ.map shift)) :
    HS (neg (ex φ) :: Δ) := by
  have h' : HProv (Formula.or (neg φ) (shift (disj Δ))) := by
    rw [shift_disj]; exact h
  have h1 : HProv (imp (shift (neg (disj Δ))) (neg φ)) :=
    htaut1 (A := Formula.or (neg φ) (shift (disj Δ)))
      (by show ∀ v, _ → tv v (imp (neg (shift (disj Δ))) (neg φ)) = true; pa_btauto) h'
  have h2 := hprov_allIntro h1
  exact htaut2 (by pa_btauto) h2 (HProv.exAll φ)

#print axioms Describability.PAEquiv.hs_all

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_axm {φ : Formula} {Δ : List Formula} (h : HProv φ) : HS (φ :: Δ) :=
  htaut1 (by pa_btauto) h

#print axioms Describability.PAEquiv.hs_axm

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_refl {t : Term} {Δ : List Formula} : HS (eq t t :: Δ) :=
  hs_axm (HProv.refl t)

#print axioms Describability.PAEquiv.hs_refl

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_leib {s t : Term} {Δ : List Formula} (φ : Formula)
    (h1 : neg (subst0 s φ) ∈ neg (eq s t) :: Δ) (h2 : subst0 t φ ∈ neg (eq s t) :: Δ) :
    HS (neg (eq s t) :: Δ) := by
  refine htaut1 (fun v hv => ?_) (HProv.leib s t φ)
  rw [tv_disj]
  simp only [tv_imp, Bool.or_eq_true, Bool.not_eq_true'] at hv
  rcases hv with hv | hv | hv
  · exact ⟨_, List.mem_cons_self .., by simp [hv]⟩
  · exact ⟨_, h1, by simp [hv]⟩
  · exact ⟨_, h2, hv⟩

#print axioms Describability.PAEquiv.hs_leib

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem hs_ind {Δ : List Formula} (ψ : Formula) (h1 : HS (subst0 .zero ψ :: Δ))
    (h2 : HS (neg ψ :: substS ψ :: Δ.map shift)) : HS (all ψ :: Δ) := by
  have h' : HProv (Formula.or (neg ψ) (Formula.or (substS ψ) (shift (disj Δ)))) := by
    rw [shift_disj]; exact h2
  have h3 : HProv (imp (shift (neg (disj Δ))) (imp ψ (substS ψ))) :=
    htaut1 (A := Formula.or (neg ψ) (Formula.or (substS ψ) (shift (disj Δ))))
      (by show ∀ v, _ → tv v (imp (neg (shift (disj Δ))) (imp ψ (substS ψ))) = true; pa_btauto) h'
  have h4 := hprov_allIntro h3
  exact htaut3 (by pa_btauto) h1 h4 (HProv.ind ψ)

#print axioms Describability.PAEquiv.hs_ind

-- Auxiliary lemma (generalization as a sequent); no separate counterpart in the paper (formalization tool).
theorem hs_gen {φ : Formula} (h : HS [φ]) : HS [all φ] :=
  (hs_single_iff _).2 (HProv.gen ((hs_single_iff _).1 h))

#print axioms Describability.PAEquiv.hs_gen

/-! ## Induction on `Prov` derivations -/

section ProvInd

open Line

variable (M : List Formula → Prop)
  (hax : ∀ φ Δ, neg φ ∈ Δ → M (φ :: Δ))
  (hwk : ∀ Γ Δ, M Γ → (∀ ψ ∈ Γ, ψ ∈ Δ) → M Δ)
  (hnn : ∀ φ Δ, M (φ :: Δ) → M (neg (neg φ) :: Δ))
  (hand : ∀ φ ψ Δ, M (φ :: Δ) → M (ψ :: Δ) → M (and φ ψ :: Δ))
  (hnand : ∀ φ ψ Δ, M (neg φ :: neg ψ :: Δ) → M (neg (and φ ψ) :: Δ))
  (hex : ∀ φ t Δ, M (subst0 t φ :: Δ) → M (ex φ :: Δ))
  (hall : ∀ φ Δ, M (neg φ :: Δ.map shift) → M (neg (ex φ) :: Δ))
  (hcut : ∀ φ Γ, M (φ :: Γ) → M (neg φ :: Γ) → M Γ)
  (haxm : ∀ φ Δ, φ ∈ baseAx → M (φ :: Δ))
  (hrefl : ∀ t Δ, M (eq t t :: Δ))
  (hleib : ∀ s t φ Δ, neg (subst0 s φ) ∈ neg (eq s t) :: Δ → subst0 t φ ∈ neg (eq s t) :: Δ →
    M (neg (eq s t) :: Δ))
  (hind : ∀ ψ Δ, M (subst0 .zero ψ :: Δ) → M (neg ψ :: substS ψ :: Δ.map shift) →
    M (all ψ :: Δ))

include hax hwk hnn hand hnand hex hall hcut haxm hrefl hleib hind in
-- Auxiliary lemma (a locally correct derivation row preserves the property); no separate counterpart in the paper (formalization tool).
theorem localOK_ind (L : Line) (hloc : localOK L = true)
    (h1 : need1 L.rule = true → M L.p1) (h2 : need2 L.rule = true → M L.p2) : M L.conc := by
  obtain ⟨Γ, r, t, φ, P1, P2⟩ := L
  simp only [Line.rule, Line.p1, Line.p2, Line.conc] at h1 h2 ⊢
  simp only [localOK, Line.rule] at hloc
  match r, hloc with
  | 0, hloc =>
    simp only [List.getD_cons_zero, rAX, memB_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc] at hloc
    cases Γ with
    | nil => simp at hloc
    | cons ψ Δ => exact hax ψ Δ (by simpa using hloc)
  | 1, hloc =>
    simp only [rWK, List.getD_cons_succ, List.getD_cons_zero, List.all_eq_true, memB_iff] at hloc
    simp only [Line.p1, Line.conc] at hloc
    exact hwk P1 Γ (h1 (by simp [need1])) hloc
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
    have := h1 (by simp [need1])
    rw [hP] at this
    rw [hΓ]
    exact hnn _ _ this
  | 3, hloc =>
    simp only [rAND, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1, Line.p2] at hloc
    obtain ⟨⟨ht, hP1⟩, hP2⟩ := hloc
    have hΓ : Γ = and (cL Γ.headI) (cR Γ.headI) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht
      | cons a l => simp only [List.headI_cons, List.tail_cons] at ht ⊢; rw [← tag_eq_and ht]
    have e1 := h1 (by simp [need1])
    have e2 := h2 (by simp [need2])
    rw [hP1] at e1; rw [hP2] at e2
    rw [hΓ]
    exact hand _ _ _ e1 e2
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
    have := h1 (by simp [need1])
    rw [hP] at this
    rw [hΓ]
    exact hnand _ _ _ this
  | 5, hloc =>
    simp only [rEX, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.tl, Line.conc, Line.p1, Line.tm] at hloc
    obtain ⟨ht, hP⟩ := hloc
    have hΓ : Γ = ex (c1 Γ.headI) :: Γ.tail := by
      cases Γ with
      | nil => simp at ht
      | cons a l => simp only [List.headI_cons, List.tail_cons] at ht ⊢; rw [← tag_eq_ex ht]
    have := h1 (by simp [need1])
    rw [hP] at this
    rw [hΓ]
    exact hex _ _ _ this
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
    have := h1 (by simp [need1])
    rw [hP] at this
    rw [hΓ]
    exact hall _ _ this
  | 7, hloc =>
    simp only [rCUT, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.conc, Line.p1, Line.p2, Line.fm] at hloc
    obtain ⟨hP1, hP2⟩ := hloc
    have e1 := h1 (by simp [need1])
    have e2 := h2 (by simp [need2])
    rw [hP1] at e1; rw [hP2] at e2
    exact hcut _ _ e1 e2
  | 8, hloc =>
    simp only [rAXM, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff, memB_iff] at hloc
    simp only [Line.hd, Line.conc] at hloc
    obtain ⟨hl, hm⟩ := hloc
    cases Γ with
    | nil => simp at hl
    | cons a l => exact haxm a l (by simpa using hm)
  | 9, hloc =>
    simp only [rREFL, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff] at hloc
    simp only [Line.hd, Line.conc] at hloc
    obtain ⟨⟨hl, ht⟩, he⟩ := hloc
    cases Γ with
    | nil => simp at hl
    | cons a l =>
      simp only [List.headI_cons] at ht he
      rw [tag_eq_eq ht, he]
      exact hrefl _ _
  | 10, hloc =>
    simp only [rLEIB, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_iff, memB_iff] at hloc
    simp only [Line.hd, Line.conc, Line.fm] at hloc
    obtain ⟨⟨⟨ht1, ht2⟩, hm1⟩, hm2⟩ := hloc
    cases Γ with
    | nil => simp at ht1
    | cons a l =>
      simp only [List.headI_cons] at ht1 ht2 hm1 hm2
      have hh : a = neg (eq (tL (c1 a)) (tR (c1 a))) := by
        conv_lhs => rw [tag_eq_neg ht1]
        rw [← tag_eq_eq ht2]
      have key : ∀ s t, a = neg (eq s t) → neg (subst0 s φ) ∈ a :: l → subst0 t φ ∈ a :: l →
          M (a :: l) := by
        rintro s t rfl e1 e2
        exact hleib s t φ l e1 e2
      exact key _ _ hh hm1 hm2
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
    have e1 := h1 (by simp [need1])
    have e2 := h2 (by simp [need2])
    rw [hP1] at e1; rw [hP2] at e2
    rw [hΓ]
    exact hind _ _ e1 e2
  | n + 12, hloc => simp at hloc

#print axioms Describability.PAEquiv.localOK_ind

include hax hwk hnn hand hnand hex hall hcut haxm hrefl hleib hind in
-- Auxiliary lemma (induction principle for `Prov` derivations); no separate counterpart in the paper (formalization tool).
theorem prov_induction {Γ : List Formula} (h : Prov Γ) : M Γ := by
  obtain ⟨p, hp, hΓ⟩ := h
  rw [valid_iff] at hp
  have key : ∀ k (hk : k < p.length), M p[k].conc := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hok := hp k hk
      simp only [lineOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', memB_iff] at hok
      obtain ⟨⟨hloc, hm1⟩, hm2⟩ := hok
      have prem : ∀ P, P ∈ (p.take k).map conc → M P := by
        intro P hP
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hP
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hL
        simp only [List.length_take] at hj
        rw [List.getElem_take]
        exact ih j (by omega) (by omega)
      refine localOK_ind M hax hwk hnn hand hnand hex hall hcut haxm hrefl hleib hind _ hloc
        (fun hn => ?_) (fun hn => ?_)
      · rcases hm1 with h | h
        · simp [hn] at h
        · exact prem _ h
      · rcases hm2 with h | h
        · simp [hn] at h
        · exact prem _ h
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hΓ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL
  exact key k hk

#print axioms Describability.PAEquiv.prov_induction

end ProvInd

/-! ## The translation: `Prov Γ → HS Γ` -/

-- Auxiliary lemma (the sequent calculus translates into the Hilbert system if the elements of
-- `baseAx` are Hilbert-provable); no separate counterpart in the paper (formalization tool).
theorem hs_of_prov (hB : ∀ φ ∈ baseAx, HProv φ) {Γ : List Formula} (h : Prov Γ) : HS Γ :=
  prov_induction HS (fun _ _ h => hs_ax h) (fun _ _ h hs => hs_wk h hs) (fun _ _ h => hs_nn h)
    (fun _ _ _ h1 h2 => hs_and h1 h2) (fun _ _ _ h => hs_nand h) (fun _ t _ h => hs_ex t h)
    (fun _ _ h => hs_all h) (fun φ _ h1 h2 => hs_cut φ h1 h2) (fun φ _ h => hs_axm (hB φ h))
    (fun _ _ => hs_refl) (fun _ _ φ _ h1 h2 => hs_leib φ h1 h2) (fun ψ _ h1 h2 => hs_ind ψ h1 h2) h

#print axioms Describability.PAEquiv.hs_of_prov

end PAEquiv

end Describability
