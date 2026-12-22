import Describability.NormalForm1

/-!
# Kleene's normal form theorem, part 2: second-order formulas

In the paper: the Σ¹₁ sets (Theorem 14(b), Corollary 15, Remark 16) are the sets definable by
Σ¹₁ formulas of second-order arithmetic. The formalization uses Kleene's normal form as the
definition (`Sigma11`, `Sigma11Cl`: ∃z ∀k B(…, z↾k) with computable B); here we
prove that this is exactly the class of sets definable by formulas
(**Kleene's normal form theorem**, `kleene_normal_form`, `kleene_normal_form_cl`).

**The language.** Number variables (de Bruijn indices), function variables (also indices), 0, S,
+, ·, function application f(t); atomic formulas t = s, t < s; ¬, ∧, ∃x (number), ∃f (function
ℕ → ℕ). A formula is *arithmetical* if it contains no function quantifier (free function
variables are allowed); it is *Σ¹₁* if it has the form ∃f₁…∃fₖ ψ with ψ arithmetical.

**Proof.**
* Formula ⇒ normal form: the arithmetical formulas and their negations fall into the class `S11`
  (atoms: terms can be evaluated from a finite initial segment; closure under ∧, ∨, ∃n, ∀n), and
  the ∃f quantifier preserves this too (`NormalForm1`).
* Normal form ⇒ formula: ∃z ∃g_y ∃g_z [g_y, g_z are the sequences of codes of y↾k, z↾k ∧
  ∀k ∃s Q(⟨n, g_y(k), g_z(k)⟩, s) = 1], where Q is primitive recursive (from the step-counting
  evaluation evaln), and the graphs of primitive recursive functions are expressible by
  arithmetical formulas (`repr_of_primrec'`, from the arithmetization of Lemma 11).
-/

namespace Describability.Normal

open Nat.Partrec (Code)

/-! ## Syntax and semantics -/

/-- Second-order terms: number variable, 0, S, +, ·, application of a function variable. -/
inductive STerm : Type
  | var : ℕ → STerm
  | zero : STerm
  | succ : STerm → STerm
  | add : STerm → STerm → STerm
  | mul : STerm → STerm → STerm
  | app : ℕ → STerm → STerm

/-- Second-order formulas: =, <, ¬, ∧, ∃ (number), ∃F (function). -/
inductive SForm : Type
  | eq : STerm → STerm → SForm
  | lt : STerm → STerm → SForm
  | neg : SForm → SForm
  | and : SForm → SForm → SForm
  | ex : SForm → SForm
  | exF : SForm → SForm

/-- A new function at the front of the function environment. -/
def fscons (f : ℕ → ℕ) (η : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | j + 1 => η j

/-- The value of a term (ρ: number variables, η: function variables). -/
def STerm.eval (ρ : ℕ → ℕ) (η : ℕ → ℕ → ℕ) : STerm → ℕ
  | var i => ρ i
  | zero => 0
  | succ t => t.eval ρ η + 1
  | add a b => a.eval ρ η + b.eval ρ η
  | mul a b => a.eval ρ η * b.eval ρ η
  | app j t => η j (t.eval ρ η)

/-- Truth in the standard model (ℕ, ℕ^ℕ). -/
def SForm.Sat : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → SForm → Prop
  | ρ, η, eq a b => a.eval ρ η = b.eval ρ η
  | ρ, η, lt a b => a.eval ρ η < b.eval ρ η
  | ρ, η, neg φ => ¬ SForm.Sat ρ η φ
  | ρ, η, and φ ψ => SForm.Sat ρ η φ ∧ SForm.Sat ρ η ψ
  | ρ, η, ex φ => ∃ a, SForm.Sat (scons a ρ) η φ
  | ρ, η, exF φ => ∃ f, SForm.Sat ρ (fscons f η) φ

/-- Arithmetical formula: it contains no function quantifier. -/
def SForm.Arith : SForm → Prop
  | eq _ _ => True
  | lt _ _ => True
  | neg φ => φ.Arith
  | and φ ψ => φ.Arith ∧ ψ.Arith
  | ex φ => φ.Arith
  | exF _ => False

/-- Σ¹₁ formula: an arithmetical formula after a prefix ∃f₁…∃fₖ of function quantifiers. -/
inductive IsSigma11F : SForm → Prop
  | arith {φ : SForm} : φ.Arith → IsSigma11F φ
  | exF {φ : SForm} : IsSigma11F φ → IsSigma11F (.exF φ)

/-- ∀x φ := ¬∃x ¬φ. -/
def SForm.all (φ : SForm) : SForm := .neg (.ex (.neg φ))

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
@[simp] theorem SForm.sat_all (ρ : ℕ → ℕ) (η : ℕ → ℕ → ℕ) (φ : SForm) :
    SForm.Sat ρ η φ.all ↔ ∀ a, SForm.Sat (scons a ρ) η φ := by
  simp [SForm.all, SForm.Sat]

#print axioms Describability.Normal.SForm.sat_all

/-! ## Connection with the Σ¹₁ toolkit -/

/-- Number environment from a list. -/
def envL (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- Function environment from a single function: η j i = h⟨j, i⟩. -/
def envH (h : ℕ → ℕ) (j i : ℕ) : ℕ := h (Nat.pair j i)

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem envL_cons (m : ℕ) (l : List ℕ) : envL (m :: l) = scons m (envL l) := by
  funext i
  cases i <;> rfl

#print axioms Describability.Normal.envL_cons

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem envH_fcons (f h : ℕ → ℕ) : envH (fcons f h) = fscons f (envH h) := by
  funext j i
  cases j <;> simp [envH, fcons, fscons]

#print axioms Describability.Normal.envH_fcons

/-- Partial evaluation from an initial segment σ of the function parameter (none if it is not
long enough). -/
def STerm.evalP (l σ : List ℕ) : STerm → Option ℕ
  | var i => some (l.getD i 0)
  | zero => some 0
  | succ t => (t.evalP l σ).map (· + 1)
  | add a b => (a.evalP l σ).bind fun x => (b.evalP l σ).map fun y => x + y
  | mul a b => (a.evalP l σ).bind fun x => (b.evalP l σ).map fun y => x * y
  | app j t => (t.evalP l σ).bind fun v => σ[Nat.pair j v]?

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem STerm.primrec_evalP (t : STerm) : Primrec₂ fun l σ => t.evalP l σ := by
  induction t with
  | var i => exact Primrec.option_some.comp ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const i))
  | zero => exact Primrec.const _
  | succ t ih => exact Primrec.option_map ih (Primrec.succ.comp Primrec.snd).to₂
  | add a b iha ihb =>
    exact Primrec.option_bind iha (Primrec.option_map (ihb.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂).to₂
  | mul a b iha ihb =>
    exact Primrec.option_bind iha (Primrec.option_map (ihb.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂).to₂
  | app j t ih =>
    exact Primrec.option_bind ih (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.const j) Primrec.snd)).to₂

#print axioms Describability.Normal.STerm.primrec_evalP

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem getElem?_prefN (h : ℕ → ℕ) (L i : ℕ) :
    (prefN h L)[i]? = if i < L then some (h i) else none := by
  split_ifs with hi
  · rw [List.getElem?_eq_getElem (by simpa using hi)]; simp [prefN]
  · exact List.getElem?_eq_none (by simp; omega)

#print axioms Describability.Normal.getElem?_prefN

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem STerm.evalP_sound (t : STerm) (l : List ℕ) (h : ℕ → ℕ) (L : ℕ) {v : ℕ}
    (hv : t.evalP l (prefN h L) = some v) : v = t.eval (envL l) (envH h) := by
  induction t generalizing v with
  | var i => simp [evalP] at hv; simp [eval, envL, hv]
  | zero => simp [evalP] at hv; simp [eval, hv]
  | succ t ih =>
    simp only [evalP, Option.map_eq_some_iff] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    simp [eval, ih ha]
  | add a b iha ihb =>
    simp only [evalP, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    simp [eval, iha hx, ihb hy]
  | mul a b iha ihb =>
    simp only [evalP, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    simp [eval, iha hx, ihb hy]
  | app j t ih =>
    simp only [evalP, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    rw [getElem?_prefN] at hv
    split_ifs at hv
    simp only [Option.some.injEq] at hv
    simp [eval, envH, ← ih hx, hv]

#print axioms Describability.Normal.STerm.evalP_sound

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem STerm.evalP_complete (t : STerm) (l : List ℕ) (h : ℕ → ℕ) :
    ∃ L₀, ∀ L, L₀ ≤ L → t.evalP l (prefN h L) = some (t.eval (envL l) (envH h)) := by
  induction t with
  | var i => exact ⟨0, fun L _ => by simp [evalP, eval, envL]⟩
  | zero => exact ⟨0, fun L _ => by simp [evalP, eval]⟩
  | succ t ih =>
    obtain ⟨L₀, hL⟩ := ih
    exact ⟨L₀, fun L hL' => by simp [evalP, eval, hL L hL']⟩
  | add a b iha ihb =>
    obtain ⟨L₁, h₁⟩ := iha
    obtain ⟨L₂, h₂⟩ := ihb
    exact ⟨max L₁ L₂, fun L hL => by
      simp [evalP, eval, h₁ L (le_of_max_le_left hL), h₂ L (le_of_max_le_right hL)]⟩
  | mul a b iha ihb =>
    obtain ⟨L₁, h₁⟩ := iha
    obtain ⟨L₂, h₂⟩ := ihb
    exact ⟨max L₁ L₂, fun L hL => by
      simp [evalP, eval, h₁ L (le_of_max_le_left hL), h₂ L (le_of_max_le_right hL)]⟩
  | app j t ih =>
    obtain ⟨L₀, hL⟩ := ih
    refine ⟨max L₀ (Nat.pair j (t.eval (envL l) (envH h)) + 1), fun L hL' => ?_⟩
    simp only [evalP, hL L (le_of_max_le_left hL'), Option.bind_some, getElem?_prefN]
    rw [if_pos (by have := le_of_max_le_right hL'; omega)]
    rfl

#print axioms Describability.Normal.STerm.evalP_complete

/-- A decidable relation on the values of two terms is open. -/
theorem op_atom (a b : STerm) {rel : ℕ → ℕ → Bool} (hrel : Primrec₂ rel) :
    Op fun (l : List ℕ) h => rel (a.eval (envL l) (envH h)) (b.eval (envL l) (envH h)) = true := by
  have hE : Computable₂ fun (l : List ℕ) (σ : List ℕ) =>
      ((a.evalP l σ).bind fun x => (b.evalP l σ).map fun y => rel x y).getD false := by
    exact ((Primrec.option_getD.comp (Primrec.option_bind (a.primrec_evalP)
      (Primrec.option_map (b.primrec_evalP.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)) (hrel.comp (Primrec.snd.comp Primrec.fst)
          Primrec.snd).to₂).to₂) (Primrec.const false)).to_comp :)
  refine ⟨fun _ t => t, fun l _ σ => ((a.evalP l σ).bind fun x => (b.evalP l σ).map
    fun y => rel x y).getD false, Computable.snd,
    hE.comp Computable.fst (Computable.snd.comp Computable.snd), fun l h => ?_⟩
  constructor
  · intro hr
    obtain ⟨L₁, h₁⟩ := a.evalP_complete l h
    obtain ⟨L₂, h₂⟩ := b.evalP_complete l h
    refine ⟨max L₁ L₂, ?_⟩
    simp [h₁ _ (le_max_left _ _), h₂ _ (le_max_right _ _), hr]
  · rintro ⟨L, hL⟩
    cases hx : a.evalP l (prefN h L) with
    | none => simp [hx] at hL
    | some x =>
      cases hy : b.evalP l (prefN h L) with
      | none => simp [hx, hy] at hL
      | some y =>
        simp only [hx, hy, Option.bind_some, Option.map_some, Option.getD_some] at hL
        rw [← a.evalP_sound l h L hx, ← b.evalP_sound l h L hy]
        exact hL

#print axioms Describability.Normal.op_atom

/-- The formula as a statement of the toolkit. -/
def PF (φ : SForm) (l : List ℕ) (h : ℕ → ℕ) : Prop := φ.Sat (envL l) (envH h)

/-- The arithmetical formulas and their negations are Σ¹₁ (in the sense of `S11`).
Formalization tool for Kleene's normal form theorem. -/
theorem S11_arith (φ : SForm) (hφ : φ.Arith) :
    S11 (PF φ) ∧ S11 fun l h => ¬ PF φ l h := by
  induction φ with
  | eq a b =>
    exact ⟨S11.of_op ((op_atom a b (rel := fun x y => decide (x = y)) Primrec.eq.decide).of_iff
        fun l h => by simp [PF, SForm.Sat]),
      S11.of_op ((op_atom a b (rel := fun x y => !decide (x = y))
        (Primrec.not.comp Primrec.eq.decide)).of_iff fun l h => by simp [PF, SForm.Sat])⟩
  | lt a b =>
    exact ⟨S11.of_op ((op_atom a b (rel := fun x y => decide (x < y)) Primrec.nat_lt.decide).of_iff
        fun l h => by simp [PF, SForm.Sat]),
      S11.of_op ((op_atom a b (rel := fun x y => !decide (x < y))
        (Primrec.not.comp Primrec.nat_lt.decide)).of_iff fun l h => by simp [PF, SForm.Sat])⟩
  | neg φ ih =>
    obtain ⟨h1, h2⟩ := ih hφ
    exact ⟨h2.of_iff fun l h => by simp [PF, SForm.Sat],
      h1.of_iff fun l h => by simp [PF, SForm.Sat]⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨a1, a2⟩ := ihφ hφ.1
    obtain ⟨b1, b2⟩ := ihψ hφ.2
    exact ⟨(a1.and b1).of_iff fun l h => by simp [PF, SForm.Sat],
      (a2.or b2).of_iff fun l h => by simp only [PF, SForm.Sat]; tauto⟩
  | ex φ ih =>
    obtain ⟨h1, h2⟩ := ih hφ
    have hc : Computable fun p : List ℕ × ℕ => p.2 :: p.1 :=
      Primrec.list_cons.to_comp.comp Computable.snd Computable.fst
    exact ⟨((h1.comp hc).exists).of_iff fun l h => by simp [PF, SForm.Sat, envL_cons],
      ((h2.comp hc).forall).of_iff fun l h => by simp [PF, SForm.Sat, envL_cons]⟩
  | exF φ _ => exact absurd hφ id

#print axioms Describability.Normal.S11_arith

/-- The Σ¹₁ formulas fall into the class `S11`. Formalization tool. -/
theorem S11_sigma11F {φ : SForm} (hφ : IsSigma11F φ) : S11 (PF φ) := by
  induction hφ with
  | arith h => exact (S11_arith _ h).1
  | exF _ ih =>
    exact ih.existsF.of_iff fun l h => by simp [PF, SForm.Sat, envH_fcons]

#print axioms Describability.Normal.S11_sigma11F

/-- The `S11` statement at the zero function is in Kleene normal form. Formalization tool. -/
theorem S11.sigma11_zero {β : Type*} [Primcodable β] {P : β → (ℕ → ℕ) → Prop} (hP : S11 P) :
    Sigma11 {b | P b fun _ => 0} := by
  obtain ⟨B, hB, hs⟩ := hP.normal
  refine ⟨fun b τ => B b ((List.range τ.length).map fun _ => 0) τ, ?_, fun b => ?_⟩
  · exact hB.comp (Computable.pair Computable.fst (Computable.pair
      ((Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
        (Primrec.const (0 : ℕ)).to₂).to_comp.comp Computable.snd) Computable.snd))
  · show P b _ ↔ _
    rw [hs b (fun _ => 0)]
    have e : ∀ k, prefN (fun _ : ℕ => (0 : ℕ)) k = (List.range k).map fun _ => 0 := fun k =>
      List.ext_getElem (by simp) fun i h1 h2 => by simp [prefN]
    simp [e]

#print axioms Describability.Normal.S11.sigma11_zero

/-- In the paper: the Σ¹₁ sets are definable by Σ¹₁ formulas of second-order arithmetic; this
direction: **a set defined by a formula is in Kleene normal form** (Σ¹₁ in the sense of the
formalization). Deviation: the single free number variable (0) of the formula is the element of
the set, and the free function variables take the constant value 0 (a Σ¹₁ definition has none
of these). -/
theorem sigma11_of_formula {φ : SForm} (hφ : IsSigma11F φ) :
    Sigma11 {n : ℕ | φ.Sat (scons n fun _ => 0) (fun _ _ => 0)} := by
  have h := (S11_sigma11F hφ).comp (f := fun n : ℕ => [n]) (Primrec.list_cons.to_comp.comp
    Computable.id (Computable.const []))
  convert h.sigma11_zero using 1
  ext n
  simp only [Set.mem_ofPred_eq, PF]
  have e1 : envL [n] = scons n fun _ => 0 := by
    funext i; cases i with
    | zero => rfl
    | succ i => simp [envL, scons]
  have e2 : envH (fun _ => 0) = fun _ _ => 0 := rfl
  rw [e1, e2]

#print axioms Describability.Normal.sigma11_of_formula

/-- In the paper: Σ¹₁ behaviour sets via formulas; this direction: **a behaviour set defined by a
formula (with one free function variable: y) is in Kleene normal form**. Deviation: every free
function variable takes the value y, the free number variables take 0. -/
theorem sigma11Cl_of_formula {φ : SForm} (hφ : IsSigma11F φ) :
    Sigma11Cl {y : ℕ → ℕ | φ.Sat (fun _ => 0) (fun _ => y)} := by
  have h := ((S11_sigma11F hφ).reindex (r := fun _ k => k.unpair.2)
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).comp
    (f := fun _ : Unit => ([] : List ℕ)) (Computable.const [])
  refine (sigma11Cl_iff_S11 _).2 (h.of_iff fun _ y => ?_)
  simp only [PF, Set.mem_setOf_eq]
  have e1 : envL [] = fun _ => 0 := by funext i; simp [envL]
  have e2 : envH (fun k => y k.unpair.2) = fun _ => y := by funext j i; simp [envH]
  rw [e1, e2]

#print axioms Describability.Normal.sigma11Cl_of_formula

/-! ## Normal form ⇒ formula -/

/-- Embedding of the first-order (PA) formulas. -/
def Term.toS : Describability.Term → STerm
  | .zero => .zero
  | .succ t => .succ (Term.toS t)
  | .add a b => .add (Term.toS a) (Term.toS b)
  | .mul a b => .mul (Term.toS a) (Term.toS b)
  | .var i => .var i

/-- See `Term.toS`. -/
def Formula.toS : Describability.Formula → SForm
  | .eq a b => .eq (Term.toS a) (Term.toS b)
  | .lt a b => .lt (Term.toS a) (Term.toS b)
  | .neg φ => .neg (Formula.toS φ)
  | .and φ ψ => .and (Formula.toS φ) (Formula.toS ψ)
  | .ex φ => .ex (Formula.toS φ)

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Term.eval_toS (ρ : ℕ → ℕ) (η : ℕ → ℕ → ℕ) (t : Describability.Term) :
    (Term.toS t).eval ρ η = t.eval ρ := by
  induction t <;> simp [Term.toS, STerm.eval, Describability.Term.eval, *]

#print axioms Describability.Normal.Term.eval_toS

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Formula.sat_toS (η : ℕ → ℕ → ℕ) (φ : Describability.Formula) (ρ : ℕ → ℕ) :
    (Formula.toS φ).Sat ρ η ↔ Describability.Formula.Sat ρ φ := by
  induction φ generalizing ρ <;>
    simp [Formula.toS, SForm.Sat, Describability.Formula.Sat, Term.eval_toS, *]

#print axioms Describability.Normal.Formula.sat_toS

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem Formula.arith_toS (φ : Describability.Formula) : (Formula.toS φ).Arith := by
  induction φ <;> simp [Formula.toS, SForm.Arith, *]

#print axioms Describability.Normal.Formula.arith_toS

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem exists_repr2 {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ Φ : Describability.Formula, ∀ ρ, Describability.Formula.Sat ρ Φ ↔ ρ 0 = f (ρ 1) (ρ 2) := by
  obtain ⟨Φ, -, hs⟩ := repr_of_primrec' (Nat.Primrec'.prim_iff₂.2 hf)
  refine ⟨Φ, fun ρ => ?_⟩
  rw [hs]
  simp [envV]

#print axioms Describability.Normal.exists_repr2

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem sat_ren3 {f : ℕ → ℕ → ℕ} {Φ : Describability.Formula}
    (hΦ : ∀ ρ, Describability.Formula.Sat ρ Φ ↔ ρ 0 = f (ρ 1) (ρ 2)) (η : ℕ → ℕ → ℕ) (a b c : ℕ)
    (ρ : ℕ → ℕ) : (Formula.toS (Φ.rename (ren3 a b c))).Sat ρ η ↔ ρ a = f (ρ b) (ρ c) := by
  rw [Formula.sat_toS, Describability.Formula.sat_rename, hΦ]
  simp [ren3]

#print axioms Describability.Normal.sat_ren3

/-- The sequence of (reversed) codes of the initial segments. -/
def cR (y : ℕ → ℕ) (k : ℕ) : ℕ := Encodable.encode (prefN y k).reverse

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem codes_iff (y g : ℕ → ℕ) :
    (g 0 = 0 ∧ ∀ i, g (i + 1) = Nat.pair (y i) (g i) + 1) ↔ g = cR y := by
  have h0 : cR y 0 = 0 := by simp [cR, prefN]
  have hs : ∀ i, cR y (i + 1) = Nat.pair (y i) (cR y i) + 1 := fun i => by
    simp [cR, prefN_succ]
  constructor
  · rintro ⟨hg0, hgs⟩
    funext k
    induction k with
    | zero => rw [hg0, h0]
    | succ k ih => rw [hgs, hs, ih]
  · rintro rfl
    exact ⟨h0, hs⟩

#print axioms Describability.Normal.codes_iff

-- Auxiliary lemma for the Kleene normal form theorem; no separate counterpart in the paper (formalization tool).
theorem ofL_cR (y : ℕ → ℕ) (k : ℕ) : (ofL (cR y k)).reverse = prefN y k := by
  simp [ofL, cR]

#print axioms Describability.Normal.ofL_cR

/-- The template formula of the normal form: for every computable B there is a Σ¹₁ formula that
(with number variable n and function variable y) expresses exactly ∃z ∀k B(n, y↾k, z↾k).
Formalization tool for Kleene's normal form theorem. -/
theorem exists_formula_normal {B : ℕ → List ℕ → List ℕ → Bool}
    (hB : Computable fun p : ℕ × List ℕ × List ℕ => B p.1 p.2.1 p.2.2) :
    ∃ φ : SForm, IsSigma11F φ ∧ ∀ n (y : ℕ → ℕ),
      φ.Sat (scons n fun _ => 0) (fun _ => y) ↔ ∃ z, ∀ k, B n (prefN y k) (prefN z k) = true := by
  -- 1. the version working on codes, and its program
  let Cn : ℕ → ℕ := fun x =>
    (B x.unpair.1 (ofL x.unpair.2.unpair.1).reverse (ofL x.unpair.2.unpair.2).reverse).toNat
  have hCn : Computable Cn := by
    have hx1 : Computable fun x : ℕ => x.unpair.1 := Computable.fst.comp Computable.unpair
    have hl : ∀ g : ℕ → ℕ, Computable g → Computable fun x : ℕ => (ofL (g x)).reverse :=
      fun g hg => Primrec.list_reverse.to_comp.comp ((Primrec.ofNat (List ℕ)).to_comp.comp hg)
    have h21 : Computable fun x : ℕ => x.unpair.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
    have h22 : Computable fun x : ℕ => x.unpair.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
    exact ((Primrec.dom_bool Bool.toNat).to_comp.comp (hB.comp (Computable.pair hx1
      (Computable.pair (hl _ h21) (hl _ h22)))) :)
  obtain ⟨cd, hcd⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hCn.partrec)
  have hcdx : ∀ x, cd.eval x = Part.some (Cn x) := fun x => by rw [hcd]; rfl
  let Q : ℕ → ℕ → ℕ := fun x s => if Code.evaln s cd x = some 1 then 1 else 0
  have hQ : Primrec₂ Q := by
    have hev : Primrec fun p : ℕ × ℕ => Code.evaln p.2 cd p.1 :=
      Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const cd))
        Primrec.fst)
    exact (Primrec.ite (Primrec.eq.comp hev (Primrec.const (some 1))) (Primrec.const 1)
      (Primrec.const 0)).to₂
  have hQ1 : ∀ x, (∃ s, Q x s = 1) ↔ Cn x = 1 := by
    intro x
    constructor
    · rintro ⟨s, hs⟩
      have he : Code.evaln s cd x = some 1 := by
        by_contra hne; simp [Q, hne] at hs
      have := Code.evaln_sound (Option.mem_def.2 he)
      rw [hcdx] at this
      exact (Part.mem_some_iff.1 this).symm
    · intro h1
      have hin : 1 ∈ cd.eval x := by rw [hcdx, h1]; exact Part.mem_some _
      obtain ⟨s, hs⟩ := Code.evaln_complete.1 hin
      exact ⟨s, by simp [Q, Option.mem_def.1 hs]⟩
  -- 2. the pairing and the graph of Q via a formula
  obtain ⟨Φp, hΦp⟩ := exists_repr2 (f := Nat.pair) Primrec₂.natPair
  obtain ⟨Φq, hΦq⟩ := exists_repr2 hQ
  let P3 : ℕ → ℕ → ℕ → SForm := fun a b c => Formula.toS (Φp.rename (ren3 a b c))
  let Q3 : ℕ → ℕ → ℕ → SForm := fun a b c => Formula.toS (Φq.rename (ren3 a b c))
  -- function variables in the body: 0 = g_z, 1 = g_y, 2 = z, 3 = y; number variable: 0 = n
  let step : ℕ → ℕ → SForm := fun g f => SForm.all (.ex (.ex (.ex (.and (P3 0 1 2)
    (.and (.eq (.var 1) (.app f (.var 3))) (.and (.eq (.var 2) (.app g (.var 3)))
      (.eq (.app g (.succ (.var 3))) (.succ (.var 0)))))))))
  let E : SForm := SForm.all (.ex (.ex (.ex (.ex (.ex (.ex (.and (.eq (.var 0) (.succ .zero))
    (.and (Q3 0 1 5) (.and (P3 1 7 2) (.and (P3 2 3 4) (.and (.eq (.var 3) (.app 1 (.var 6)))
      (.eq (.var 4) (.app 0 (.var 6))))))))))))))
  let body : SForm := .and (.eq (.app 1 .zero) .zero) (.and (.eq (.app 0 .zero) .zero)
    (.and (step 1 3) (.and (step 0 2) E)))
  refine ⟨.exF (.exF (.exF body)), ?_, fun n y => ?_⟩
  · refine .exF (.exF (.exF (.arith ?_)))
    simp [body, step, E, P3, Q3, SForm.Arith, SForm.all, Formula.arith_toS]
  · have hP3 := sat_ren3 hΦp
    have hQ3 := sat_ren3 hΦq
    have hstep : ∀ (ρ : ℕ → ℕ) (η : ℕ → ℕ → ℕ) (g f : ℕ),
        (step g f).Sat ρ η ↔ ∀ i, η g (i + 1) = Nat.pair (η f i) (η g i) + 1 := by
      intro ρ η g f
      simp only [step, P3, SForm.sat_all, SForm.Sat, hP3, STerm.eval, scons]
      constructor
      · intro H i
        obtain ⟨b, a, c, hc, ha, hb, hg⟩ := H i
        rw [hg, hc, ha, hb]
      · intro H i
        exact ⟨_, _, _, rfl, rfl, rfl, H i⟩
    have hE : ∀ (η : ℕ → ℕ → ℕ),
        E.Sat (scons n fun _ => 0) η ↔
          ∀ k, ∃ s, Q (Nat.pair n (Nat.pair (η 1 k) (η 0 k))) s = 1 := by
      intro η
      simp only [E, P3, Q3, SForm.sat_all, SForm.Sat, hP3, hQ3, STerm.eval, scons]
      constructor
      · intro H k
        obtain ⟨s, b, a, p, x, r, hr, hq, hx, hp, ha, hb⟩ := H k
        refine ⟨s, ?_⟩
        rw [← ha, ← hb, ← hp, ← hx, ← hq, hr]
      · intro H k
        obtain ⟨s, hs⟩ := H k
        exact ⟨s, _, _, _, _, _, rfl, hs.symm, rfl, rfl, rfl, rfl⟩
    simp only [body, SForm.Sat, STerm.eval, hstep, hE]
    simp only [fscons]
    constructor
    · rintro ⟨z, gy, gz, hy0, hz0, hys, hzs, hk⟩
      have ey := (codes_iff y gy).1 ⟨hy0, hys⟩
      have ez := (codes_iff z gz).1 ⟨hz0, hzs⟩
      refine ⟨z, fun k => ?_⟩
      have := (hQ1 _).1 (hk k)
      simp only [Cn, Nat.unpair_pair, ey, ez, ofL_cR] at this
      simpa using this
    · rintro ⟨z, hz⟩
      obtain ⟨hy0, hys⟩ := (codes_iff y (cR y)).2 rfl
      obtain ⟨hz0, hzs⟩ := (codes_iff z (cR z)).2 rfl
      refine ⟨z, cR y, cR z, hy0, hz0, hys, hzs, fun k => (hQ1 _).2 ?_⟩
      simp only [Cn, Nat.unpair_pair, ofL_cR, hz k]
      rfl

#print axioms Describability.Normal.exists_formula_normal

/-- In the paper: the notion of Σ¹₁ (Theorem 14(b), Corollary 15) — **Kleene's normal form
theorem** for sets of numbers: A ⊆ ℕ is in Kleene normal form (∃z ∀k B(n, z↾k), `Sigma11`)
exactly when it is definable by a Σ¹₁ formula of second-order arithmetic. Deviation: the free
number variable of the defining formula is the one with index 0, and the free function variables
take the constant value 0. -/
theorem kleene_normal_form (A : Set ℕ) :
    Sigma11 A ↔ ∃ φ : SForm, IsSigma11F φ ∧
      ∀ n, n ∈ A ↔ φ.Sat (scons n fun _ => 0) (fun _ _ => 0) := by
  constructor
  · rintro ⟨B, hB, hA⟩
    obtain ⟨φ, hφ, hs⟩ := exists_formula_normal (B := fun n _ τ => B n τ)
      (hB.comp Computable.fst (Computable.snd.comp Computable.snd))
    exact ⟨φ, hφ, fun n => (hA n).trans (hs n fun _ => 0).symm⟩
  · rintro ⟨φ, hφ, hs⟩
    convert sigma11_of_formula hφ using 1
    ext n
    exact hs n

#print axioms Describability.Normal.kleene_normal_form

/-- In the paper: the notion of Σ¹₁ hypotheses (Theorem 14(b), Remark 16) — **Kleene's normal
form theorem** for behaviour sets (ℕ-valued behaviours): H is in Kleene normal form
(`Sigma11Cl`) exactly when it is defined by a Σ¹₁ formula in which the behaviour is the
free function variable. Deviation: every free function variable takes the value y, the free
number variables take 0. -/
theorem kleene_normal_form_cl (H : Set (ℕ → ℕ)) :
    Sigma11Cl H ↔ ∃ φ : SForm, IsSigma11F φ ∧ ∀ y, y ∈ H ↔ φ.Sat (fun _ => 0) (fun _ => y) := by
  constructor
  · rintro ⟨B, hB, hH⟩
    obtain ⟨φ, hφ, hs⟩ := exists_formula_normal (B := fun _ σ τ => B σ τ)
      (hB.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
    have e : (scons 0 fun _ => 0) = fun _ => 0 := by
      funext i; cases i <;> rfl
    refine ⟨φ, hφ, fun y => (hH y).trans ?_⟩
    rw [← e]
    exact (hs 0 y).symm
  · rintro ⟨φ, hφ, hs⟩
    convert sigma11Cl_of_formula hφ using 1
    ext y
    exact hs y

#print axioms Describability.Normal.kleene_normal_form_cl

/-- In the paper: the notion of a hyperarithmetic function (Theorem 14(b)) — by Kleene's normal
form theorem, the formalized definition (the graph is Δ¹₁: it is in Kleene normal form, and so is
its complement) coincides with the graph and its complement both being definable by Σ¹₁
formulas. -/
theorem hyperarithmetic_iff_formula (f : ℕ → ℕ) :
    Hyperarithmetic f ↔
      (∃ φ : SForm, IsSigma11F φ ∧
        ∀ p : ℕ, f p.unpair.1 = p.unpair.2 ↔ φ.Sat (scons p fun _ => 0) (fun _ _ => 0)) ∧
      (∃ ψ : SForm, IsSigma11F ψ ∧
        ∀ p : ℕ, f p.unpair.1 ≠ p.unpair.2 ↔ ψ.Sat (scons p fun _ => 0) (fun _ _ => 0)) := by
  -- the graph as a subset of ℕ (with pair codes)
  have e1 : ∀ A : Set (ℕ × ℕ), Sigma11 A ↔ Sigma11 {p : ℕ | p.unpair ∈ A} := by
    intro A
    constructor
    · intro h
      exact sigma11_preimage (fun p : ℕ => p.unpair) Computable.unpair h
    · intro h
      convert sigma11_preimage (fun q : ℕ × ℕ => Nat.pair q.1 q.2)
        (Primrec₂.natPair.to_comp) h using 1
      ext q; simp
  simp only [Hyperarithmetic, Delta11]
  rw [e1, e1, kleene_normal_form, kleene_normal_form]
  rfl

#print axioms Describability.Normal.hyperarithmetic_iff_formula

end Describability.Normal
