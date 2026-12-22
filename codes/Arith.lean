import Describability.Prop13

/-!
# Arithmetization: representability of the primitive recursive functions

The graph of every primitive recursive function (`Nat.Primrec'`) is definable in the language of
arithmetic (0, S, +, ·, =, <, ¬, ∧, ∃). The step of primitive recursion is done with Gödel's
β-function (Mathlib: `Nat.beta`, `Nat.beta_unbeta_coe`).

Consequence: the statement "the e-th program halts on input 0" can be written, computably from
e, as an arithmetical sentence, so Tarski's theorem (true arithmetic is not decidable) and the
"H5 excludes all machines" part of Proposition 13 can be proved without hypotheses.
-/

namespace Describability

open Formula

/-! ## Renaming variables -/

/-- Renaming lifted under a bound variable: 0 ↦ 0, i + 1 ↦ f i + 1. -/
def liftRen (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => f i + 1

namespace Term

/-- Renaming variables in a term. -/
def rename (f : ℕ → ℕ) : Term → Term
  | zero => zero
  | succ t => succ (t.rename f)
  | add a b => add (a.rename f) (b.rename f)
  | mul a b => mul (a.rename f) (b.rename f)
  | var i => var (f i)

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem eval_rename (f : ℕ → ℕ) (ρ : ℕ → ℕ) (t : Term) :
    (t.rename f).eval ρ = t.eval (ρ ∘ f) := by
  induction t <;> simp [rename, eval, *]

#print axioms Describability.Term.eval_rename

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem closedBelow_rename {f : ℕ → ℕ} {j k : ℕ} {t : Term} (h : t.ClosedBelow j)
    (hf : ∀ i < j, f i < k) : (t.rename f).ClosedBelow k := by
  induction t with
  | zero => trivial
  | succ t ih => exact ih h
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | var i => exact hf i h

#print axioms Describability.Term.closedBelow_rename

end Term

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem scons_comp_liftRen (a : ℕ) (ρ f : ℕ → ℕ) : scons a ρ ∘ liftRen f = scons a (ρ ∘ f) := by
  funext i
  cases i <;> rfl

#print axioms Describability.scons_comp_liftRen

namespace Formula

/-- Renaming variables in a formula (lifted under the bound variables). -/
def rename : (ℕ → ℕ) → Formula → Formula
  | f, eq a b => eq (a.rename f) (b.rename f)
  | f, lt a b => lt (a.rename f) (b.rename f)
  | f, neg φ => neg (rename f φ)
  | f, and φ ψ => and (rename f φ) (rename f ψ)
  | f, ex φ => ex (rename (liftRen f) φ)

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_rename (f : ℕ → ℕ) (ρ : ℕ → ℕ) (φ : Formula) :
    Sat ρ (φ.rename f) ↔ Sat (ρ ∘ f) φ := by
  induction φ generalizing f ρ with
  | eq a b => simp [rename, Sat]
  | lt a b => simp [rename, Sat]
  | neg φ ih => simp [rename, Sat, ih]
  | and φ ψ ihφ ihψ => simp [rename, Sat, ihφ, ihψ]
  | ex φ ih => simp [rename, Sat, ih, scons_comp_liftRen]

#print axioms Describability.Formula.sat_rename

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem closedBelow_rename {f : ℕ → ℕ} {j k : ℕ} {φ : Formula} (h : φ.ClosedBelow j)
    (hf : ∀ i < j, f i < k) : (φ.rename f).ClosedBelow k := by
  induction φ generalizing f j k with
  | eq a b => exact ⟨Term.closedBelow_rename h.1 hf, Term.closedBelow_rename h.2 hf⟩
  | lt a b => exact ⟨Term.closedBelow_rename h.1 hf, Term.closedBelow_rename h.2 hf⟩
  | neg φ ih => exact ih h hf
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1 hf, ihψ h.2 hf⟩
  | ex φ ih =>
    refine ih (j := j + 1) h fun i hi => ?_
    cases i with
    | zero => simp [liftRen]
    | succ i => simp only [liftRen]; have := hf i (by omega); omega

#print axioms Describability.Formula.closedBelow_rename

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem closedBelow_mono {φ : Formula} {j k : ℕ} (h : φ.ClosedBelow j) (hjk : j ≤ k) :
    φ.ClosedBelow k := by
  have := closedBelow_rename (f := id) (k := k) h (fun i hi => by simp; omega)
  have hidT : ∀ t : Term, t.rename id = t := by
    intro t; induction t <;> simp [Term.rename, *]
  have hid : ∀ ψ : Formula, ψ.rename id = ψ := by
    intro ψ
    induction ψ with
    | eq a b => simp [rename, hidT]
    | lt a b => simp [rename, hidT]
    | neg ψ ih => simp [rename, ih]
    | and ψ χ ihψ ihχ => simp [rename, ihψ, ihχ]
    | ex ψ ih =>
      have : liftRen id = id := by funext i; cases i <;> rfl
      simp [rename, this, ih]
  rwa [hid] at this

#print axioms Describability.Formula.closedBelow_mono

/-- Unfolding closedness constructor by constructor (without unfolding the subformulas). -/
theorem cb_ex {k : ℕ} {φ : Formula} : (ex φ).ClosedBelow k ↔ φ.ClosedBelow (k + 1) := Iff.rfl

#print axioms Describability.Formula.cb_ex

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cb_and {k : ℕ} {φ ψ : Formula} :
    (and φ ψ).ClosedBelow k ↔ φ.ClosedBelow k ∧ ψ.ClosedBelow k := Iff.rfl

#print axioms Describability.Formula.cb_and

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cb_neg {k : ℕ} {φ : Formula} : (neg φ).ClosedBelow k ↔ φ.ClosedBelow k := Iff.rfl

#print axioms Describability.Formula.cb_neg

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cb_eq {k : ℕ} {a b : Term} :
    (eq a b).ClosedBelow k ↔ a.ClosedBelow k ∧ b.ClosedBelow k := Iff.rfl

#print axioms Describability.Formula.cb_eq

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cb_lt {k : ℕ} {a b : Term} :
    (lt a b).ClosedBelow k ↔ a.ClosedBelow k ∧ b.ClosedBelow k := Iff.rfl

#print axioms Describability.Formula.cb_lt

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cbT_var {k i : ℕ} : (Term.var i).ClosedBelow k ↔ i < k := Iff.rfl

#print axioms Describability.Formula.cbT_var

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cbT_zero {k : ℕ} : Term.zero.ClosedBelow k ↔ True := Iff.rfl

#print axioms Describability.Formula.cbT_zero

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem cbT_succ {k : ℕ} {t : Term} : (Term.succ t).ClosedBelow k ↔ t.ClosedBelow k := Iff.rfl

#print axioms Describability.Formula.cbT_succ

/-! ## Abbreviations -/

/-- The formula IsTrue (0 = 0). -/
def tt : Formula := eq .zero .zero

/-- Disjunction: ¬(¬φ ∧ ¬ψ). -/
def or (φ ψ : Formula) : Formula := neg (and (neg φ) (neg ψ))

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_tt (ρ : ℕ → ℕ) : Sat ρ tt := by simp [tt, Sat, Term.eval]

#print axioms Describability.Formula.sat_tt

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_or (ρ : ℕ → ℕ) (φ ψ : Formula) : Sat ρ (or φ ψ) ↔ Sat ρ φ ∨ Sat ρ ψ := by
  simp [or, Sat]; tauto

#print axioms Describability.Formula.sat_or

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_neg (ρ : ℕ → ℕ) (φ : Formula) : Sat ρ (neg φ) ↔ ¬ Sat ρ φ := Iff.rfl

#print axioms Describability.Formula.sat_neg

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_and (ρ : ℕ → ℕ) (φ ψ : Formula) : Sat ρ (and φ ψ) ↔ Sat ρ φ ∧ Sat ρ ψ :=
  Iff.rfl

#print axioms Describability.Formula.sat_and

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_ex (ρ : ℕ → ℕ) (φ : Formula) : Sat ρ (ex φ) ↔ ∃ a, Sat (scons a ρ) φ :=
  Iff.rfl

#print axioms Describability.Formula.sat_ex

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_eq (ρ : ℕ → ℕ) (a b : Term) : Sat ρ (eq a b) ↔ a.eval ρ = b.eval ρ := Iff.rfl

#print axioms Describability.Formula.sat_eq

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_lt (ρ : ℕ → ℕ) (a b : Term) : Sat ρ (lt a b) ↔ a.eval ρ < b.eval ρ := Iff.rfl

#print axioms Describability.Formula.sat_lt

/-- Finite conjunction. -/
def andList (l : List Formula) : Formula := l.foldr and tt

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
@[simp] theorem sat_andList (ρ : ℕ → ℕ) (l : List Formula) :
    Sat ρ (andList l) ↔ ∀ φ ∈ l, Sat ρ φ := by
  induction l with
  | nil => simp [andList]
  | cons φ l ih => simp [andList] at ih ⊢; simp [ih]

#print axioms Describability.Formula.sat_andList

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem closedBelow_andList {k : ℕ} {l : List Formula} (h : ∀ φ ∈ l, φ.ClosedBelow k) :
    (andList l).ClosedBelow k := by
  induction l with
  | nil => simp [andList, tt, ClosedBelow, Term.ClosedBelow]
  | cons φ l ih =>
    exact ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

#print axioms Describability.Formula.closedBelow_andList

/-- n-fold existential quantifier. -/
def exN : ℕ → Formula → Formula
  | 0, φ => φ
  | k + 1, φ => ex (exN k φ)

end Formula

/-- Prepends `k` new values to the valuation: w i for i < k, otherwise ρ (i − k). -/
def prep (k : ℕ) (w : Fin k → ℕ) (ρ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then w ⟨i, h⟩ else ρ (i - k)

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem prep_scons (k : ℕ) (w : Fin k → ℕ) (a : ℕ) (ρ : ℕ → ℕ) :
    prep k w (scons a ρ) = prep (k + 1) (Fin.snoc w a) ρ := by
  funext i
  simp only [prep]
  by_cases h1 : i < k
  · have h2 : i < k + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
    exact (Fin.snoc_castSucc (α := fun _ => ℕ) a w ⟨i, h1⟩).symm
  · by_cases h3 : i = k
    · subst h3
      simp only [lt_self_iff_false, ↓reduceDIte, Nat.sub_self, lt_add_iff_pos_right,
        Nat.lt_one_iff, pos_of_gt]
      exact (Fin.snoc_last (α := fun _ => ℕ) a w).symm
    · have h4 : ¬ i < k + 1 := by omega
      simp only [h1, h4, ↓reduceDIte]
      obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
      rw [show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega]
      rfl

#print axioms Describability.prep_scons

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem Formula.sat_exN (k : ℕ) (φ : Formula) (ρ : ℕ → ℕ) :
    Sat ρ (exN k φ) ↔ ∃ w : Fin k → ℕ, Sat (prep k w ρ) φ := by
  induction k generalizing ρ with
  | zero =>
    have hp : ∀ w : Fin 0 → ℕ, prep 0 w ρ = ρ := fun w => funext fun i => by simp [prep]
    simp only [exN, hp]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    simp only [exN, sat_ex, ih, prep_scons]
    constructor
    · rintro ⟨a, w, h⟩; exact ⟨_, h⟩
    · rintro ⟨w, h⟩
      refine ⟨w (Fin.last k), Fin.init w, ?_⟩
      rwa [Fin.snoc_init_self]

#print axioms Describability.Formula.sat_exN

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem Formula.closedBelow_exN {k n : ℕ} {φ : Formula} (h : φ.ClosedBelow (n + k)) :
    (exN k φ).ClosedBelow n := by
  induction k generalizing n with
  | zero => simpa [exN] using h
  | succ k ih => exact ih (n := n + 1) (by rwa [show n + 1 + k = n + (k + 1) by omega])

#print axioms Describability.Formula.closedBelow_exN

/-! ## Defining the β-function -/

/-- p = pair(a, b), variables: 0 = p, 1 = a, 2 = b. -/
def pairF : Formula :=
  .or (.and (.lt (.var 1) (.var 2)) (.eq (.var 0) (.add (.mul (.var 2) (.var 2)) (.var 1))))
    (.and (.neg (.lt (.var 1) (.var 2)))
      (.eq (.var 0) (.add (.add (.mul (.var 1) (.var 1)) (.var 1)) (.var 2))))

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem sat_pairF (ρ : ℕ → ℕ) : Sat ρ pairF ↔ ρ 0 = Nat.pair (ρ 1) (ρ 2) := by
  simp only [pairF, sat_or, sat_and, sat_lt, sat_eq, sat_neg, Term.eval, Nat.pair]
  split_ifs with h <;> simp [h]

#print axioms Describability.sat_pairF

/-- out = β(s, i), variables: 0 = out, 1 = s, 2 = i.
∃a ∃b (s = pair(a, b) ∧ out < (i+1)·b + 1 ∧ ∃q a = q·((i+1)·b + 1) + out). -/
def betaF : Formula :=
  -- under the two ∃: 0 = b, 1 = a, 2 = out, 3 = s, 4 = i
  .ex (.ex (.and (pairF.rename (fun j => if j = 0 then 3 else if j = 1 then 1 else 0))
    (.and (.lt (.var 2) (.add (.mul (.succ (.var 4)) (.var 0)) (.succ .zero)))
      -- under the third ∃: 0 = q, 1 = b, 2 = a, 3 = out, 4 = s, 5 = i
      (.ex (.eq (.var 2) (.add (.mul (.var 0) (.add (.mul (.succ (.var 5)) (.var 1))
        (.succ .zero))) (.var 3)))))))

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem sat_betaF (ρ : ℕ → ℕ) : Sat ρ betaF ↔ ρ 0 = Nat.beta (ρ 1) (ρ 2) := by
  simp only [betaF, sat_ex, sat_and, sat_rename, sat_pairF, sat_lt, sat_eq, Term.eval,
    Function.comp]
  simp only [scons, ↓reduceIte, one_ne_zero, Nat.beta]
  constructor
  · rintro ⟨a, b, hp, hlt, q, hq⟩
    have hu : (ρ 1).unpair = (a, b) := by rw [hp]; exact Nat.unpair_pair a b
    rw [hu, hq]
    simp only
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  · intro h
    refine ⟨(ρ 1).unpair.1, (ρ 1).unpair.2, by simp [Nat.pair_unpair], ?_, ?_⟩
    · rw [h]; exact Nat.mod_lt _ (by omega)
    · refine ⟨(ρ 1).unpair.1 / ((ρ 2 + 1) * (ρ 1).unpair.2 + 1), ?_⟩
      rw [h]
      exact (Nat.div_add_mod' _ _).symm

#print axioms Describability.sat_betaF

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem closedBelow_betaF : betaF.ClosedBelow 3 := by decide

#print axioms Describability.closedBelow_betaF

/-! ## Representability -/

/-- The values 1, …, n of the valuation as a vector (the inputs of the function). -/
def envV (ρ : ℕ → ℕ) (n : ℕ) : List.Vector ℕ n := List.Vector.ofFn fun i : Fin n => ρ (i + 1)

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem envV_ext {ρ₁ ρ₂ : ℕ → ℕ} {n : ℕ} (h : ∀ m, ρ₁ (m + 1) = ρ₂ (m + 1)) :
    envV ρ₁ n = envV ρ₂ n := by
  simp [envV, h]

#print axioms Describability.envV_ext

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem envV_succ (ρ : ℕ → ℕ) (n : ℕ) :
    envV ρ (n + 1) = ρ 1 ::ᵥ envV (fun i => ρ (i + 1)) n := by
  apply List.Vector.ext
  intro m
  cases m using Fin.cases with
  | zero => simp [envV]
  | succ m => simp [envV]

#print axioms Describability.envV_succ

/-- The function `F` is representable: there is a formula φ (with free variables < n + 1) such
that φ(z, x₁, …, xₙ) ⇔ z = F(x₁, …, xₙ); the variable with index 0 is the output. -/
def Repr (n : ℕ) (F : List.Vector ℕ n → ℕ) : Prop :=
  ∃ φ : Formula, φ.ClosedBelow (n + 1) ∧ ∀ ρ, Sat ρ φ ↔ ρ 0 = F (envV ρ n)

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem repr_zero : Repr 0 fun _ => 0 :=
  ⟨.eq (.var 0) .zero, by decide, fun ρ => by simp [Term.eval]⟩

#print axioms Describability.repr_zero

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem repr_succ : Repr 1 fun v => v.head + 1 :=
  ⟨.eq (.var 0) (.succ (.var 1)), by decide, fun ρ => by simp [Term.eval, envV]⟩

#print axioms Describability.repr_succ

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem repr_get {n : ℕ} (i : Fin n) : Repr n fun v => v.get i :=
  ⟨.eq (.var 0) (.var (i + 1)), by simp [ClosedBelow, Term.ClosedBelow],
    fun ρ => by simp [Term.eval, envV]⟩

#print axioms Describability.repr_get

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem repr_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Repr n f) (hg : ∀ i, Repr m (g i)) :
    Repr m fun a => f (List.Vector.ofFn fun i => g i a) := by
  obtain ⟨φf, hcf, hsf⟩ := hf
  choose φg hcg hsg using hg
  let rG : Fin n → ℕ → ℕ := fun i j => if j = 0 then i else n + j
  let rF : ℕ → ℕ := fun j => if j = 0 then n else j - 1
  let ψ : Formula := .and (andList (List.ofFn fun i => (φg i).rename (rG i))) (φf.rename rF)
  refine ⟨exN n ψ, closedBelow_exN ⟨closedBelow_andList fun φ hφ => ?_, ?_⟩, fun ρ => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
    refine closedBelow_rename (hcg i) fun j hj => ?_
    simp only [rG]; split_ifs <;> omega
  · refine closedBelow_rename hcf fun j hj => ?_
    simp only [rF]; split_ifs <;> omega
  -- semantics
  have hG : ∀ (w : Fin n → ℕ) i, envV (prep n w ρ ∘ rG i) m = envV ρ m := fun w i =>
    envV_ext fun k => by simp [rG, prep]
  have hF : ∀ w : Fin n → ℕ, envV (prep n w ρ ∘ rF) n = List.Vector.ofFn w := fun w => by
    apply List.Vector.ext
    intro k
    simp [envV, rF, prep]
  simp only [sat_exN, ψ, sat_and, sat_andList, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, sat_rename, hsg, hsf, hG, hF]
  simp only [Function.comp, rG, rF, prep, ↓reduceIte, Fin.is_lt, ↓reduceDIte, lt_self_iff_false,
    Nat.sub_self]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [h]
    congr 1
    apply List.Vector.ext
    intro k
    simp [hw k]
  · intro h
    exact ⟨fun i => g i (envV ρ m), fun i => rfl, h⟩

#print axioms Describability.repr_comp

/-- Characterization of primitive recursion via the β-function: z = h(y), where h(0) = F0 and
h(i+1) = G i (h i), if and only if there is a sequence code s with β(s, 0) = F0,
β(s, i+1) = G i (β(s, i)) for every i < y, and β(s, y) = z. -/
theorem beta_rec_iff (F0 : ℕ) (G : ℕ → ℕ → ℕ) (y z : ℕ) :
    (∃ s, Nat.beta s 0 = F0 ∧ (∀ i < y, Nat.beta s (i + 1) = G i (Nat.beta s i)) ∧
      z = Nat.beta s y) ↔ z = Nat.rec (motive := fun _ => ℕ) F0 (fun i IH => G i IH) y := by
  set h : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) F0 (fun i IH => G i IH) k with hh
  constructor
  · rintro ⟨s, h0, hstep, rfl⟩
    have : ∀ k ≤ y, Nat.beta s k = h k := by
      intro k hk
      induction k with
      | zero => exact h0
      | succ k ih => rw [hstep k (by omega), ih (by omega)]
    exact this y le_rfl
  · intro hz
    let l : List ℕ := List.ofFn fun i : Fin (y + 1) => h i
    have hb : ∀ k ≤ y, Nat.beta (Nat.unbeta l) k = h k := by
      intro k hk
      have := Nat.beta_unbeta_coe l ⟨k, by simp [l]; omega⟩
      rw [this]
      simp only [l, Fin.getElem_fin, List.getElem_ofFn]
    refine ⟨Nat.unbeta l, by rw [hb 0 (by omega)]; rfl, fun i hi => ?_, ?_⟩
    · rw [hb (i + 1) (by omega), hb i (by omega)]
    · rw [hb y le_rfl, hz]

#print axioms Describability.beta_rec_iff

/-- Three-variable renaming: 0 ↦ a, 1 ↦ b, everything else ↦ c. -/
def ren3 (a b c : ℕ) (j : ℕ) : ℕ := if j = 0 then a else if j = 1 then b else c

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem repr_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Repr n f) (hg : Repr (n + 2) g) :
    Repr (n + 1) fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  obtain ⟨φf, hcf, hsf⟩ := hf
  obtain ⟨φg, hcg, hsg⟩ := hg
  -- variables of the body: 0 = s, 1 = z, 2 = y, 3 + j = x_j
  let rf : ℕ → ℕ := fun j => if j = 0 then 1 else j + 4
  let rg : ℕ → ℕ := fun j => if j = 0 then 1 else if j = 1 then 3 else if j = 2 then 2 else j + 4
  -- A: ∃u ∃i₀ (i₀ = 0 ∧ u = β(s, i₀) ∧ u = f(x)); variables: 0 = i₀, 1 = u, 2 = s, 5 + j = x_j
  let A : Formula := .ex (.ex (.and (.eq (.var 0) .zero)
    (.and (betaF.rename (ren3 1 2 0)) (φf.rename rf))))
  -- Q: ∃u ∃u' ∃i₁ (i₁ = i+1 ∧ u = β(s,i) ∧ u' = β(s,i₁) ∧ u' = g(i, u, x));
  -- variables: 0 = i₁, 1 = u', 2 = u, 3 = i, 4 = s, 7 + j = x_j
  let Q : Formula := .ex (.ex (.ex (.and (.eq (.var 0) (.succ (.var 3)))
    (.and (betaF.rename (ren3 2 4 3)) (.and (betaF.rename (ren3 1 4 0)) (φg.rename rg))))))
  -- B: ∀ i < y Q, i.e. ¬∃i (i < y ∧ ¬Q); variables: 0 = i, 3 = y
  let B : Formula := .neg (.ex (.and (.lt (.var 0) (.var 3)) (.neg Q)))
  -- C: z = β(s, y)
  let C : Formula := betaF.rename (ren3 1 0 2)
  refine ⟨.ex (.and A (.and B C)), ?_, fun ρ => ?_⟩
  · have h3 := closedBelow_betaF
    have hr3 : ∀ {a b c k : ℕ}, a < k → b < k → c < k → ∀ i < 3, ren3 a b c i < k :=
      fun ha hb hc i _ => by simp only [ren3]; split_ifs <;> assumption
    simp only [cb_ex, cb_and, cb_neg, cb_eq, cb_lt, cbT_var, cbT_zero, cbT_succ, A, B, C, Q]
    repeat' first
      | omega
      | exact True.intro
      | exact closedBelow_rename h3 (hr3 (by omega) (by omega) (by omega))
      | exact closedBelow_rename hcf fun j hj => by simp only [rf]; split_ifs <;> omega
      | exact closedBelow_rename hcg fun j hj => by simp only [rg]; split_ifs <;> omega
      | refine ⟨?_, ?_⟩
  -- semantics
  set x : List.Vector ℕ n := envV (fun i => ρ (i + 1)) n with hx
  have hv : envV ρ (n + 1) = ρ 1 ::ᵥ x := envV_succ ρ n
  rw [hv]
  simp only [List.Vector.head_cons, List.Vector.tail_cons]
  rw [← beta_rec_iff]
  have hxA : ∀ i₀ u s : ℕ,
      envV (scons i₀ (scons u (scons s ρ)) ∘ rf) n = x := fun i₀ u s =>
    envV_ext fun k => by simp [rf, scons]
  have hxQ : ∀ i₁ u' u i s : ℕ,
      envV (scons i₁ (scons u' (scons u (scons i (scons s ρ)))) ∘ rg) (n + 2) =
        i ::ᵥ u ::ᵥ x := fun i₁ u' u i s => by
    rw [envV_succ, envV_succ]
    simp only [Function.comp, rg, scons, one_ne_zero, ↓reduceIte]
    congr 2
  simp only [sat_ex, sat_and, sat_eq, sat_lt, sat_neg, sat_rename, sat_betaF, hsf, hsg, hxA, hxQ,
    Term.eval, Function.comp, ren3, scons, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, rf, rg, A, B, C, Q]
  constructor
  · rintro ⟨s, ⟨u, i₀, hi₀, hu, hf'⟩, hB, hC⟩
    refine ⟨s, by rw [← hf', hu, hi₀], fun i hi => ?_, hC⟩
    by_contra hne
    exact hB ⟨i, hi, fun ⟨a2, a3, a4, h4, h2, h3, hg'⟩ => hne (by subst h4 h2; rw [← h3]; exact hg')⟩
  · rintro ⟨s, h0, hstep, hC⟩
    exact ⟨s, ⟨_, 0, rfl, rfl, h0⟩, fun ⟨i, hi, hn⟩ => hn ⟨_, _, i + 1, rfl, rfl, rfl, hstep i hi⟩,
      hC⟩

#print axioms Describability.repr_prec

/-- Every primitive recursive function is representable (induction on the structure of
`Nat.Primrec'`). -/
theorem repr_of_primrec' {n : ℕ} {F : List.Vector ℕ n → ℕ} (hF : Nat.Primrec' F) : Repr n F := by
  induction hF with
  | zero => exact repr_zero
  | succ => exact repr_succ
  | get i => exact repr_get i
  | comp g _ _ hf hg => exact repr_comp g hf hg
  | prec _ _ hf hg => exact repr_prec hf hg

#print axioms Describability.repr_of_primrec'

/-! ## The arithmetical sentence of halting -/

open Nat.Partrec

/-- `haltStep e s = 1` if the program with code e halts on input 0 within s steps. -/
def haltStep (e s : ℕ) : ℕ := bif (Code.evaln s (Denumerable.ofNat Code e) 0).isSome then 1 else 0

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem primrec_haltStep : Primrec₂ haltStep :=
  Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0))))
    (Primrec.const 1) (Primrec.const 0)

#print axioms Describability.primrec_haltStep

-- Auxiliary lemma for the arithmetization needed for Lemma 11 and Propositions 12–13; no separate counterpart in the paper (formalization tool).
theorem halts_iff (c : Code) : (c.eval 0).Dom ↔ ∃ s, haltStep (Encodable.encode c) s = 1 := by
  simp only [haltStep, Denumerable.ofNat_encode, Part.dom_iff_mem, Code.evaln_complete]
  constructor
  · rintro ⟨x, k, hk⟩
    refine ⟨k, ?_⟩
    simp [Option.mem_def.1 hk]
  · rintro ⟨k, hk⟩
    cases h : Code.evaln k c 0 with
    | none => simp [h] at hk
    | some x => exact ⟨x, k, h⟩

#print axioms Describability.halts_iff

/-- The formula of halting: the program whose code is the free variable with index 0 (e) halts
on input 0. -/
theorem exists_haltF : ∃ H : Formula, H.ClosedBelow 1 ∧
    ∀ c : Code, (Sat (scons (Encodable.encode c) ρ₀) H ↔ (c.eval 0).Dom) := by
  obtain ⟨Φ, hc, hs⟩ := repr_of_primrec' (Nat.Primrec'.prim_iff₂.2 primrec_haltStep)
  -- under two ∃: 0 = z, 1 = s, 2 = e
  refine ⟨.ex (.ex (.and (.eq (.var 0) (.succ .zero)) (Φ.rename (ren3 0 2 1)))), ?_, fun c => ?_⟩
  · refine ⟨⟨by simp [Term.ClosedBelow], trivial⟩, closedBelow_rename hc fun i hi => ?_⟩
    simp only [ren3]; split_ifs <;> omega
  · rw [halts_iff]
    have hv : ∀ a b : ℕ, envV (scons b (scons a (scons (Encodable.encode c) ρ₀)) ∘ ren3 0 2 1) 2 =
        Encodable.encode c ::ᵥ a ::ᵥ List.Vector.nil := fun a b => by
      apply List.Vector.ext
      intro m
      fin_cases m
      · simp [envV, ren3, scons]
      · simp [envV, ren3, scons]; rfl
    simp only [sat_ex, sat_and, sat_eq, sat_rename, hs, hv, Term.eval, Function.comp, ren3,
      ↓reduceIte, scons, List.Vector.head_cons, List.Vector.tail_cons]
    constructor
    · rintro ⟨s, z, rfl, h⟩; exact ⟨s, h.symm⟩
    · rintro ⟨s, h⟩; exact ⟨s, 1, rfl, h.symm⟩

#print axioms Describability.exists_haltF

/-- In the paper: proof of Proposition 13, "by Tarski's (1936) theorem … χ_TA is not computable".
Here via reduction to the halting problem: the statement "the e-th program halts on input 0" can
be written, computably from e, as a sentence, so if χ_TA were computable, the halting problem
would be decidable (Mathlib: `ComputablePred.halting_problem`). -/
theorem chiTA_not_computable : ¬ Computable chiTA := by
  intro h
  obtain ⟨H, hc, hs⟩ := exists_haltF
  have hcl : ∀ e, (H.inst 0 e).ClosedBelow 0 := fun e => closedBelow_inst e hc
  have hsent : Computable fun e : ℕ => enc (H.inst 0 e) :=
    (primrec_enc.comp (primrec_inst.comp Primrec.id (Primrec.const (H, 0)))).to_comp
  apply ComputablePred.halting_problem 0
  classical
  refine ⟨inferInstance, (h.comp (hsent.comp Computable.encode)).of_eq fun c => ?_⟩
  rw [Bool.eq_iff_iff, chiTA_enc (hcl _), sat_inst, insertAt_zero, hs c]
  simp

#print axioms Describability.chiTA_not_computable

/-- In the paper: Proposition 13, "H5 excludes all machines", now without hypotheses. -/
theorem prop13_excludes : ExcludesMachinesN H5N :=
  prop13_excludes_iff.2 chiTA_not_computable

#print axioms Describability.prop13_excludes

end Describability
