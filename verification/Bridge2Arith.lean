import Bridge2Syntax

/-!
# The arithmetic part of the specification and the repository: truth, Π₁ sentences, enumerations

The translation `un` preserves satisfaction in every structure, sentences, bounded formulas and Π₁
formulas. From an arbitrary `ArithmeticEnumeration` of the specification we obtain a `Pi1Enum` of
the repository with the same truth values (`pi1Of`), and we show that an `ArithmeticEnumeration`
exists.
-/

open Describability Describability.Formula

namespace Bridge2

/-! ## Satisfaction in an arbitrary structure -/

/-- Extending a valuation with a new value of index 0. -/
def gcons {α : Type} (a : α) (ρ : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => ρ i

/-- The value of a repository term in a structure of the specification. -/
def evM (M : ArithStructure) (ρ : ℕ → M.Carrier) : Term → M.Carrier
  | .zero => M.zero
  | .succ t => M.succ (evM M ρ t)
  | .add a b => M.add (evM M ρ a) (evM M ρ b)
  | .mul a b => M.mul (evM M ρ a) (evM M ρ b)
  | .var i => ρ i

/-- Satisfaction of a repository formula in a structure of the specification. -/
def SatM (M : ArithStructure) : (ℕ → M.Carrier) → Formula → Prop
  | ρ, .eq a b => evM M ρ a = evM M ρ b
  | ρ, .lt a b => M.lt (evM M ρ a) (evM M ρ b)
  | ρ, .neg φ => ¬ SatM M ρ φ
  | ρ, .and φ ψ => SatM M ρ φ ∧ SatM M ρ ψ
  | ρ, .ex φ => ∃ a, SatM M (gcons a ρ) φ

variable {M : ArithStructure}

-- Auxiliary lemma for the bridge of the arithmetic part (Lemma 11, Proposition 12).
theorem gcons_liftRen (a : M.Carrier) (ρ : ℕ → M.Carrier) (f : ℕ → ℕ) :
    gcons a ρ ∘ liftRen f = gcons a (ρ ∘ f) := by
  funext i; cases i <;> rfl

#print axioms Bridge2.gcons_liftRen

-- Auxiliary lemma for the bridge of the arithmetic part (Lemma 11, Proposition 12).
theorem evM_rename (f : ℕ → ℕ) (ρ : ℕ → M.Carrier) (t : Term) :
    evM M ρ (t.rename f) = evM M (ρ ∘ f) t := by
  induction t <;> simp [Term.rename, evM, *]

#print axioms Bridge2.evM_rename

-- Auxiliary lemma for the bridge of the arithmetic part (Lemma 11, Proposition 12).
theorem satM_rename (f : ℕ → ℕ) (ρ : ℕ → M.Carrier) (φ : Formula) :
    SatM M ρ (φ.rename f) ↔ SatM M (ρ ∘ f) φ := by
  induction φ generalizing f ρ with
  | eq a b => simp [Formula.rename, SatM, evM_rename]
  | lt a b => simp [Formula.rename, SatM, evM_rename]
  | neg φ ih => simp [Formula.rename, SatM, ih]
  | and φ ψ ih1 ih2 => simp [Formula.rename, SatM, ih1, ih2]
  | ex φ ih => simp [Formula.rename, SatM, ih, gcons_liftRen]

#print axioms Bridge2.satM_rename

-- Auxiliary lemma for the bridge of the arithmetic part (Lemma 11, Proposition 12).
theorem eval_tm (ρ : ℕ → M.Carrier) (t : ArithTerm) : t.eval M ρ = evM M ρ (tm t) := by
  induction t <;> simp [ArithTerm.eval, tm, evM, *]

#print axioms Bridge2.eval_tm

/-- The translation preserves satisfaction in every structure of the specification. -/
theorem holds_iff (ρ : ℕ → M.Carrier) (φ : ArithFormula) : φ.Holds M ρ ↔ SatM M ρ (un φ) := by
  induction φ generalizing ρ with
  | eq t u => simp [ArithFormula.Holds, un, SatM, eval_tm]
  | lt t u => simp [ArithFormula.Holds, un, SatM, eval_tm]
  | neg φ ih => simp [ArithFormula.Holds, un, SatM, ih]
  | and φ ψ ih1 ih2 => simp [ArithFormula.Holds, un, SatM, ih1, ih2]
  | «exists» x φ ih =>
    simp only [ArithFormula.Holds, un, SatM, ih, satM_rename]
    refine exists_congr fun a => ?_
    have : gcons a ρ ∘ bnd x = Function.update ρ x a := by
      funext y
      by_cases h : y = x <;> simp [bnd, h, gcons]
    rw [this]

#print axioms Bridge2.holds_iff

-- Auxiliary lemma for the bridge of the arithmetic part (Lemma 11, Proposition 12).
theorem evM_std (ρ : ℕ → ℕ) (t : Term) : evM standardArithmetic ρ t = t.eval ρ := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evM, Term.eval, ih]; rfl
  | add a b ih1 ih2 => simp only [evM, Term.eval, ih1, ih2]; rfl
  | mul a b ih1 ih2 => simp only [evM, Term.eval, ih1, ih2]; rfl
  | var i => rfl

#print axioms Bridge2.evM_std

/-- In ℕ this is the repository's satisfaction relation. -/
theorem satM_std (ρ : ℕ → ℕ) (φ : Formula) : SatM standardArithmetic ρ φ ↔ Sat ρ φ := by
  induction φ generalizing ρ with
  | eq a b => simp only [SatM, Sat, evM_std]; rfl
  | lt a b => simp only [SatM, Sat, evM_std]; rfl
  | neg φ ih => simp only [SatM, Sat, ih]
  | and φ ψ ih1 ih2 => simp only [SatM, Sat, ih1, ih2]
  | ex φ ih =>
    have : ∀ a : ℕ, (gcons a ρ : ℕ → ℕ) = scons a ρ := fun a => by funext i; cases i <;> rfl
    simp only [SatM, Sat]
    exact exists_congr fun a => (ih _).trans (iff_of_eq (congrArg (fun r => Sat r φ) (this a)))

#print axioms Bridge2.satM_std

/-- Truth in ℕ is the repository's truth. -/
theorem spec_trueInNat_iff (φ : ArithFormula) : TrueInNat φ ↔ Sat ρ₀ (un φ) :=
   (holds_iff (M := standardArithmetic) _ φ).trans (satM_std _ _)

#print axioms Bridge2.spec_trueInNat_iff

/-! ## Free variables -/

/-- The index i occurs in the term. -/
def OccT (i : ℕ) : Term → Prop
  | .zero => False
  | .succ t => OccT i t
  | .add a b => OccT i a ∨ OccT i b
  | .mul a b => OccT i a ∨ OccT i b
  | .var j => j = i

/-- The index i occurs free in the formula. -/
def Occ : ℕ → Formula → Prop
  | i, .eq a b => OccT i a ∨ OccT i b
  | i, .lt a b => OccT i a ∨ OccT i b
  | i, .neg φ => Occ i φ
  | i, .and φ ψ => Occ i φ ∨ Occ i ψ
  | i, .ex φ => Occ (i + 1) φ

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem closedBelowT_iff (k : ℕ) (t : Term) : t.ClosedBelow k ↔ ∀ i, OccT i t → i < k := by
  induction t with
  | zero => simp [Term.ClosedBelow, OccT]
  | succ t ih => simpa [Term.ClosedBelow, OccT] using ih
  | add a b ih1 ih2 => simp only [Term.ClosedBelow, OccT, ih1, ih2, or_imp, forall_and]
  | mul a b ih1 ih2 => simp only [Term.ClosedBelow, OccT, ih1, ih2, or_imp, forall_and]
  | var i => simp [Term.ClosedBelow, OccT]

#print axioms Bridge2.closedBelowT_iff

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem closedBelow_iff (k : ℕ) (φ : Formula) : φ.ClosedBelow k ↔ ∀ i, Occ i φ → i < k := by
  induction φ generalizing k with
  | eq a b => simp only [ClosedBelow, Occ, closedBelowT_iff, or_imp, forall_and]
  | lt a b => simp only [ClosedBelow, Occ, closedBelowT_iff, or_imp, forall_and]
  | neg φ ih => simpa [ClosedBelow, Occ] using ih k
  | and φ ψ ih1 ih2 => simp only [ClosedBelow, Occ, ih1, ih2, or_imp, forall_and]
  | ex φ ih =>
    simp only [ClosedBelow, Occ, ih]
    constructor
    · intro h i hi; have := h _ hi; omega
    · intro h i hi
      cases i with
      | zero => omega
      | succ i => have := h i hi; omega

#print axioms Bridge2.closedBelow_iff

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem occT_rename (f : ℕ → ℕ) (i : ℕ) (t : Term) :
    OccT i (t.rename f) ↔ ∃ j, OccT j t ∧ f j = i := by
  induction t with
  | zero => simp [Term.rename, OccT]
  | succ t ih => simpa [Term.rename, OccT] using ih
  | add a b ih1 ih2 => simp only [Term.rename, OccT, ih1, ih2, or_and_right, exists_or]
  | mul a b ih1 ih2 => simp only [Term.rename, OccT, ih1, ih2, or_and_right, exists_or]
  | var j => simp [Term.rename, OccT]

#print axioms Bridge2.occT_rename

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem occ_rename (f : ℕ → ℕ) (i : ℕ) (φ : Formula) :
    Occ i (φ.rename f) ↔ ∃ j, Occ j φ ∧ f j = i := by
  induction φ generalizing f i with
  | eq a b => simp only [Formula.rename, Occ, occT_rename, or_and_right, exists_or]
  | lt a b => simp only [Formula.rename, Occ, occT_rename, or_and_right, exists_or]
  | neg φ ih => simpa [Formula.rename, Occ] using ih f i
  | and φ ψ ih1 ih2 => simp only [Formula.rename, Occ, ih1, ih2, or_and_right, exists_or]
  | ex φ ih =>
    simp only [Formula.rename, Occ, ih]
    constructor
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => simp [liftRen] at h
      | succ j => exact ⟨j, hj, by simpa [liftRen] using h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j + 1, hj, by simp [liftRen, h]⟩

#print axioms Bridge2.occ_rename

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem mem_freeVarsT (x : ℕ) (t : ArithTerm) : x ∈ t.freeVars ↔ OccT x (tm t) := by
  induction t with
  | var y => simp [ArithTerm.freeVars, tm, OccT, eq_comm]
  | zero => simp [ArithTerm.freeVars, tm, OccT]
  | succ t ih => simpa [ArithTerm.freeVars, tm, OccT] using ih
  | add a b ih1 ih2 => simp [ArithTerm.freeVars, tm, OccT, ih1, ih2]
  | mul a b ih1 ih2 => simp [ArithTerm.freeVars, tm, OccT, ih1, ih2]

#print axioms Bridge2.mem_freeVarsT

/-- The free variables are the free indices of the translation. -/
theorem mem_freeVars (x : ℕ) (φ : ArithFormula) : x ∈ φ.freeVars ↔ Occ x (un φ) := by
  induction φ generalizing x with
  | eq a b => simp [ArithFormula.freeVars, un, Occ, mem_freeVarsT]
  | lt a b => simp [ArithFormula.freeVars, un, Occ, mem_freeVarsT]
  | neg φ ih => simpa [ArithFormula.freeVars, un, Occ] using ih x
  | and φ ψ ih1 ih2 => simp [ArithFormula.freeVars, un, Occ, ih1, ih2]
  | «exists» y φ ih =>
    simp only [ArithFormula.freeVars, un, Occ, Finset.mem_erase, occ_rename, ih]
    constructor
    · rintro ⟨h, hx⟩; exact ⟨x, hx, by simp [bnd, h]⟩
    · rintro ⟨j, hj, h⟩
      by_cases hy : j = y
      · simp [bnd, hy] at h
      · simp only [bnd, hy, ite_false, Nat.add_right_cancel_iff] at h
        subst h; exact ⟨hy, hj⟩

#print axioms Bridge2.mem_freeVars

/-- The sentences are the closed formulas of the repository. -/
theorem spec_isArithSentence_iff (φ : ArithFormula) :
    IsArithSentence φ ↔ (un φ).ClosedBelow 0 := by
  rw [closedBelow_iff, IsArithSentence, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun x => by rw [mem_freeVars]; simp

#print axioms Bridge2.spec_isArithSentence_iff

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem exists_boundT (t : Term) : ∃ x, ∀ i, OccT i t → i < x := by
  induction t with
  | zero => exact ⟨0, fun _ h => h.elim⟩
  | succ t ih => exact ih
  | add a b ih1 ih2 =>
    obtain ⟨x, hx⟩ := ih1; obtain ⟨y, hy⟩ := ih2
    exact ⟨x + y, fun i h => h.elim (fun h => by have := hx i h; omega)
      (fun h => by have := hy i h; omega)⟩
  | mul a b ih1 ih2 =>
    obtain ⟨x, hx⟩ := ih1; obtain ⟨y, hy⟩ := ih2
    exact ⟨x + y, fun i h => h.elim (fun h => by have := hx i h; omega)
      (fun h => by have := hy i h; omega)⟩
  | var j => exact ⟨j + 1, fun i h => by have : j = i := h; omega⟩

#print axioms Bridge2.exists_boundT

-- Auxiliary lemma for the free variables (Lemma 11, Proposition 12).
theorem exists_bound (φ : Formula) : ∃ x, ∀ i, Occ i φ → i < x := by
  have two : ∀ {P Q : ℕ → Prop}, (∃ x, ∀ i, P i → i < x) → (∃ x, ∀ i, Q i → i < x) →
      ∃ x, ∀ i, P i ∨ Q i → i < x := by
    rintro P Q ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun i h => h.elim (fun h => by have := hx i h; omega)
      (fun h => by have := hy i h; omega)⟩
  induction φ with
  | eq a b => exact two (exists_boundT a) (exists_boundT b)
  | lt a b => exact two (exists_boundT a) (exists_boundT b)
  | neg φ ih => exact ih
  | and φ ψ ih1 ih2 => exact two ih1 ih2
  | ex φ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x, fun i h => by have := hx _ h; omega⟩

#print axioms Bridge2.exists_bound

/-! ## Every repository formula is a translation -/

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem renameT_congr {f g : ℕ → ℕ} (t : Term) (h : ∀ i, OccT i t → f i = g i) :
    t.rename f = t.rename g := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Term.rename, ih h]
  | add a b ih1 ih2 => simp only [Term.rename, ih1 fun i hi => h i (Or.inl hi),
      ih2 fun i hi => h i (Or.inr hi)]
  | mul a b ih1 ih2 => simp only [Term.rename, ih1 fun i hi => h i (Or.inl hi),
      ih2 fun i hi => h i (Or.inr hi)]
  | var i => simp only [Term.rename, h i rfl]

#print axioms Bridge2.renameT_congr

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem rename_congr {f g : ℕ → ℕ} (φ : Formula) (h : ∀ i, Occ i φ → f i = g i) :
    φ.rename f = φ.rename g := by
  induction φ generalizing f g with
  | eq a b => simp only [Formula.rename, renameT_congr a fun i hi => h i (Or.inl hi),
      renameT_congr b fun i hi => h i (Or.inr hi)]
  | lt a b => simp only [Formula.rename, renameT_congr a fun i hi => h i (Or.inl hi),
      renameT_congr b fun i hi => h i (Or.inr hi)]
  | neg φ ih => simp only [Formula.rename, ih h]
  | and φ ψ ih1 ih2 => simp only [Formula.rename, ih1 fun i hi => h i (Or.inl hi),
      ih2 fun i hi => h i (Or.inr hi)]
  | ex φ ih =>
    simp only [Formula.rename]
    rw [ih fun i hi => ?_]
    cases i with
    | zero => rfl
    | succ i => simp only [liftRen, h i hi]

#print axioms Bridge2.rename_congr

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem renameT_renameT (f g : ℕ → ℕ) (t : Term) : (t.rename f).rename g = t.rename (g ∘ f) := by
  induction t <;> simp [Term.rename, *]

#print axioms Bridge2.renameT_renameT

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem rename_rename (f g : ℕ → ℕ) (φ : Formula) : (φ.rename f).rename g = φ.rename (g ∘ f) := by
  induction φ generalizing f g with
  | eq a b => simp [Formula.rename, renameT_renameT]
  | lt a b => simp [Formula.rename, renameT_renameT]
  | neg φ ih => simp [Formula.rename, ih]
  | and φ ψ ih1 ih2 => simp [Formula.rename, ih1, ih2]
  | ex φ ih =>
    have : liftRen g ∘ liftRen f = liftRen (g ∘ f) := by funext i; cases i <;> rfl
    simp [Formula.rename, ih, this]

#print axioms Bridge2.rename_rename

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem renameT_id (t : Term) : t.rename id = t := by
  induction t <;> simp [Term.rename, *]

#print axioms Bridge2.renameT_id

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem rename_id (φ : Formula) : φ.rename id = φ := by
  have : liftRen id = id := by funext i; cases i <;> rfl
  induction φ <;> simp [Formula.rename, renameT_id, *]

#print axioms Bridge2.rename_id

-- Auxiliary lemma for the translation of the syntax (Lemma 11, Proposition 12).
theorem size_rename (f : ℕ → ℕ) (φ : Formula) : (φ.rename f).size = φ.size := by
  induction φ generalizing f <;> simp [Formula.rename, Formula.size, *]

#print axioms Bridge2.size_rename

/-- Every formula of the repository is the translation of a named formula. -/
theorem un_surj (ψ : Formula) : ∃ φ, un φ = ψ := by
  induction hn : ψ.size using Nat.strong_induction_on generalizing ψ with
  | _ n ih =>
  cases ψ with
  | eq a b => exact ⟨.eq (nt a) (nt b), by simp [un]⟩
  | lt a b => exact ⟨.lt (nt a) (nt b), by simp [un]⟩
  | neg ψ =>
    obtain ⟨φ, h⟩ := ih ψ.size (by simp [← hn, Formula.size]) ψ rfl
    exact ⟨.neg φ, by simp [un, h]⟩
  | and ψ χ =>
    obtain ⟨φ, h⟩ := ih ψ.size (by simp [← hn, Formula.size]) ψ rfl
    obtain ⟨φ', h'⟩ := ih χ.size (by simp [← hn, Formula.size]) χ rfl
    exact ⟨.and φ φ', by simp [un, h, h']⟩
  | ex ψ =>
    obtain ⟨x, hx⟩ := exists_bound ψ
    let g : ℕ → ℕ := fun i => i.casesOn x id
    obtain ⟨φ, h⟩ := ih ψ.size (by simp [← hn, Formula.size]) (ψ.rename g) (size_rename _ _)
    refine ⟨.exists x φ, ?_⟩
    simp only [un, h, rename_rename]
    rw [rename_congr (g := id) ψ fun i hi => ?_, rename_id]
    cases i with
    | zero => simp [g, bnd]
    | succ i => have := hx _ hi; simp [g, bnd, show i ≠ x by omega]

#print axioms Bridge2.un_surj

/-! ## Bounded formulas and Π₁ formulas -/

-- Auxiliary lemma for the bounded formulas (Lemma 11).
theorem fresh0_iff (t : Term) : t.Fresh0 ↔ ¬ OccT 0 t := by
  induction t <;> simp [Term.Fresh0, OccT, *]

#print axioms Bridge2.fresh0_iff

-- Auxiliary lemma for the bounded formulas (Lemma 11).
theorem isD0_of_rename {φ : Formula} : ∀ {f : ℕ → ℕ}, IsD0 (φ.rename f) → IsD0 φ := by
  induction hn : φ.size using Nat.strong_induction_on generalizing φ with
  | _ n ih =>
  intro f h
  cases φ with
  | eq a b => exact .eq _ _
  | lt a b => exact .lt _ _
  | neg φ =>
    cases h with
    | neg h => exact .neg (ih φ.size (by simp [← hn, Formula.size]) rfl h)
  | and φ ψ =>
    cases h with
    | and h h' =>
      exact .and (ih φ.size (by simp [← hn, Formula.size]) rfl h)
        (ih ψ.size (by simp [← hn, Formula.size]) rfl h')
  | ex φ =>
    cases φ with
    | and a c =>
      cases a with
      | lt s t =>
        cases s with
        | var j =>
          simp only [Formula.rename, Term.rename] at h
          generalize hj : liftRen f j = j' at h
          generalize ht : t.rename (liftRen f) = t' at h
          cases h with
          | bex hf h =>
            have hj0 : j = 0 := by
              cases j with
              | zero => rfl
              | succ j => simp [liftRen] at hj
            subst hj0
            refine .bex ?_ (ih c.size (by simp [← hn, Formula.size]) rfl h)
            rw [fresh0_iff, ← ht, occT_rename] at hf
            rw [fresh0_iff]
            exact fun h0 => hf ⟨0, h0, rfl⟩
        | _ => simp only [Formula.rename, Term.rename] at h; cases h
      | _ => simp only [Formula.rename] at h; cases h
    | _ => simp only [Formula.rename] at h; cases h

#print axioms Bridge2.isD0_of_rename

/-- The bounded formulas are the Δ₀ formulas of the repository. -/
theorem spec_isBoundedFormula_iff (φ : ArithFormula) : IsBoundedFormula φ ↔ IsD0 (un φ) := by
  constructor
  · intro h
    induction h with
    | eq t u => exact .eq _ _
    | lt t u => exact .lt _ _
    | neg _ ih => exact .neg ih
    | and _ _ ih1 ih2 => exact .and ih1 ih2
    | @existsBounded x t φ hb _ ih =>
      simp only [un, tm, Formula.rename, Term.rename, show bnd x x = 0 by simp [bnd]]
      refine .bex ?_ (ih.rename _)
      rw [fresh0_iff, occT_rename]
      rintro ⟨j, hj, h⟩
      by_cases hx : j = x
      · subst hx; exact hb ((mem_freeVarsT _ _).2 hj)
      · simp [bnd, hx] at h
  · intro h
    induction φ with
    | eq t u => exact .eq _ _
    | lt t u => exact .lt _ _
    | neg φ ih => cases h with | neg h => exact .neg (ih h)
    | and φ ψ ih1 ih2 => cases h with | and h h' => exact .and (ih1 h) (ih2 h')
    | «exists» x φ ih =>
      cases φ with
      | and a c =>
        cases a with
        | lt s t =>
          cases s with
          | var y =>
            simp only [un, tm, Formula.rename, Term.rename] at h
            generalize hj : bnd x y = j' at h
            generalize ht : (tm t).rename (bnd x) = t' at h
            generalize hc : (un c).rename (bnd x) = c' at h
            cases h with
            | bex hf h =>
              have hy : y = x := by
                by_contra hne
                simp [bnd, hne] at hj
              subst hy
              have hc0 : IsD0 (un c) := isD0_of_rename (hc ▸ h)
              have := ih (.and (.lt _ _) hc0)
              cases this with
              | and _ hbc =>
                refine .existsBounded (fun hm => ?_) hbc
                rw [fresh0_iff, ← ht, occT_rename] at hf
                exact hf ⟨y, (mem_freeVarsT _ _).1 hm, by simp [bnd]⟩
          | _ => simp only [un, tm, Formula.rename, Term.rename] at h; cases h
        | _ => simp only [un, Formula.rename] at h; cases h
      | _ => simp only [un, Formula.rename] at h; cases h

#print axioms Bridge2.spec_isBoundedFormula_iff

/-- k universal quantifiers, each written as ¬∃¬ (the specification's Π₁ formulas have this form;
the repository's `allN` writes ¬∃ᵏ¬). -/
def allI : ℕ → Formula → Formula
  | 0, δ => δ
  | k + 1, δ => .neg (.ex (.neg (allI k δ)))

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem allI_of_rename (k : ℕ) : ∀ (f : ℕ → ℕ) (ψ δ : Formula), IsD0 δ → ψ.rename f = allI k δ →
    ∃ δ', IsD0 δ' ∧ ψ = allI k δ' := by
  induction k with
  | zero => exact fun f ψ δ hd h => ⟨ψ, isD0_of_rename (f := f) (by rw [h]; exact hd), rfl⟩
  | succ k ih =>
    intro f ψ δ hd h
    simp only [allI] at h
    cases ψ with
    | neg ψ =>
      cases ψ with
      | ex ψ =>
        cases ψ with
        | neg ψ =>
          simp only [Formula.rename, Formula.neg.injEq, Formula.ex.injEq] at h
          obtain ⟨δ', hd', h'⟩ := ih _ _ _ hd h
          exact ⟨δ', hd', by rw [h', allI]⟩
        | _ => simp [Formula.rename] at h
      | _ => simp [Formula.rename] at h
    | _ => simp [Formula.rename] at h

#print axioms Bridge2.allI_of_rename

/-- The specification's Π₁ formulas: a block of universal quantifiers and a Δ₀ formula. -/
theorem spec_isPiOneFormula_iff (φ : ArithFormula) :
    IsPiOneFormula φ ↔ ∃ k δ, IsD0 δ ∧ un φ = allI k δ := by
  constructor
  · intro h
    induction h with
    | bounded h => exact ⟨0, _, (spec_isBoundedFormula_iff _).1 h, rfl⟩
    | @«forall» x φ _ ih =>
      obtain ⟨k, δ, hd, h⟩ := ih
      have key : ∀ k (f : ℕ → ℕ) (δ : Formula), IsD0 δ →
          ∃ δ', IsD0 δ' ∧ (allI k δ).rename f = allI k δ' := by
        intro k
        induction k with
        | zero => exact fun f δ hd => ⟨_, hd.rename f, rfl⟩
        | succ k ih =>
          intro f δ hd
          obtain ⟨δ', hd', h⟩ := ih (liftRen f) δ hd
          exact ⟨δ', hd', by simp only [allI, Formula.rename, h]⟩
      obtain ⟨δ', hd', h'⟩ := key k (bnd x) δ hd
      exact ⟨k + 1, δ', hd', by simp only [un, Formula.rename, h, h', allI]⟩
  · rintro ⟨k, δ, hd, h⟩
    induction k generalizing φ δ with
    | zero => exact .bounded ((spec_isBoundedFormula_iff _).2 (h ▸ hd))
    | succ k ih =>
      simp only [allI] at h
      cases φ with
      | neg φ =>
        cases φ with
        | «exists» x φ =>
          cases φ with
          | neg φ =>
            simp only [un, Formula.rename, Formula.neg.injEq, Formula.ex.injEq] at h
            obtain ⟨δ', hd', h'⟩ := allI_of_rename k _ _ _ hd h
            exact .forall (ih φ δ' hd' h')
          | _ => simp [un, Formula.rename] at h
        | _ => simp [un] at h
      | _ => simp [un] at h

#print axioms Bridge2.spec_isPiOneFormula_iff

/-! ## From an enumeration of the specification to one of the repository -/

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem sat_allI (k : ℕ) (δ : Formula) (ρ : ℕ → ℕ) :
    Sat ρ (allI k δ) ↔ ∀ w : Fin k → ℕ, Sat (prep k w ρ) δ := by
  induction k generalizing ρ with
  | zero =>
    have hp : ∀ w : Fin 0 → ℕ, prep 0 w ρ = ρ := fun w => funext fun i => by simp [prep]
    simp [allI, hp]
  | succ k ih =>
    simp only [allI, sat_neg, sat_ex, not_exists, not_not, ih, prep_scons]
    constructor
    · intro h v
      have := h (v (Fin.last k)) (Fin.init v)
      rwa [Fin.snoc_init_self] at this
    · intro h a w; exact h _

#print axioms Bridge2.sat_allI

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem closedBelow_allI (k j : ℕ) (δ : Formula) :
    (allI k δ).ClosedBelow j ↔ δ.ClosedBelow (j + k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [allI, cb_neg, cb_ex, ih]
    rw [show j + 1 + k = j + (k + 1) by omega]

#print axioms Bridge2.closedBelow_allI

/-- Has the formula the form ∀x φ (that is ¬∃x¬φ)? -/
def isAll (φ : Formula) : Bool :=
  decide (tag φ = 2) && (decide (tag (c1 φ) = 4) && decide (tag (c1 (c1 φ)) = 2))

/-- Removes the outer universal quantifiers, at most n, and counts them. -/
def strips : ℕ → Formula → Formula × ℕ
  | 0, φ => (φ, 0)
  | n + 1, φ => bif isAll (strips n φ).1 then (strip (strips n φ).1, (strips n φ).2 + 1)
      else strips n φ

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem isAll_d0 {δ : Formula} (h : IsD0 δ) : isAll δ = false := by
  cases h with
  | neg h => cases h <;> simp [isAll]
  | _ => simp [isAll]

#print axioms Bridge2.isAll_d0

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem strips_allI {δ : Formula} (h : IsD0 δ) (k n : ℕ) :
    strips n (allI k δ) = (allI (k - n) δ, min n k) := by
  induction n with
  | zero => simp [strips]
  | succ n ih =>
    simp only [strips, ih]
    by_cases hk : n < k
    · obtain ⟨m, hm⟩ : ∃ m, k - n = m + 1 := ⟨k - n - 1, by omega⟩
      have h1 : k - (n + 1) = m := by omega
      have h2 : min n k + 1 = min (n + 1) k := by omega
      simp [hm, h1, allI, isAll, strip, h2]
    · have h1 : k - n = 0 := by omega
      have h2 : k - (n + 1) = 0 := by omega
      simp only [h1, h2, allI, isAll_d0 h, Bool.cond_false]
      simp; omega

#print axioms Bridge2.strips_allI

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem le_enc_allI (k : ℕ) (δ : Formula) : k ≤ enc (allI k δ) := by
  induction k with
  | zero => omega
  | succ k ih => simp only [allI, enc]; omega

#print axioms Bridge2.le_enc_allI

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem primrec_isAll : Primrec isAll := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have ht : ∀ n, Primrec fun φ : Formula => decide (tag φ = n) := fun n =>
    Primrec.eq.decide.comp primrec_tag (Primrec.const n)
  exact hand.comp (ht 2) (hand.comp ((ht 4).comp primrec_c1)
    ((ht 2).comp (primrec_c1.comp primrec_c1)))

#print axioms Bridge2.primrec_isAll

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem primrec_strips : Primrec fun φ : Formula => strips (enc φ) φ := by
  have hs : Primrec₂ fun (_ : Formula) (p : ℕ × (Formula × ℕ)) =>
      bif isAll p.2.1 then (strip p.2.1, p.2.2 + 1) else p.2 := by
    have h2 : Primrec fun q : Formula × (ℕ × (Formula × ℕ)) => q.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.cond (primrec_isAll.comp (Primrec.fst.comp h2))
      (Primrec.pair (primrec_strip.comp (Primrec.fst.comp h2))
        (Primrec.succ.comp (Primrec.snd.comp h2))) h2
  refine (Primrec.nat_rec' primrec_enc (Primrec.pair Primrec.id (Primrec.const 0)) hs).of_eq
    fun φ => ?_
  generalize enc φ = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [strips, ← ih]

#print axioms Bridge2.primrec_strips

/-- The inner quantifiers of the contraction, from inside out. -/
def balls (K : ℕ) (δ : Formula) : ℕ → Formula
  | 0 => δ
  | j + 1 => ballB (K - j) (balls K δ j)

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem balls_eq (K : ℕ) (δ : Formula) (j : ℕ) (h : j ≤ K) : balls K δ j = ballsB (K - j) j δ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [balls, ballsB, ih (by omega)]
    rw [show K - (j + 1) + 1 = K - j by omega]

#print axioms Bridge2.balls_eq

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem primrec_balls : Primrec₂ fun (K : ℕ) (δ : Formula) => ballsB 0 K δ := by
  have hb : Primrec₂ ballB :=
    primrec_neg.comp (primrec_ex.comp (primrec_and.comp (primrec_lt.comp (Primrec.const _)
      (Term.primrec_succ.comp (Term.primrec_var.comp Primrec.fst))) (primrec_neg.comp Primrec.snd)))
  have hs : Primrec₂ fun (q : ℕ × Formula) (p : ℕ × Formula) => ballB (q.1 - p.1) p.2 :=
    hb.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec' (f := fun q : ℕ × Formula => q.1) (g := fun q => q.2)
    Primrec.fst Primrec.snd hs).of_eq fun q => ?_
  obtain ⟨K, δ⟩ := q
  have : ∀ j, (Nat.rec (motive := fun _ => Formula) δ
      (fun n IH => ballB (K - n) IH) j) = balls K δ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [balls, ← ih]
  rw [this, balls_eq K δ K le_rfl, Nat.sub_self]

#print axioms Bridge2.primrec_balls

/-- The contraction of a block of universal quantifiers into one; a formula with exactly one
universal quantifier is not changed. -/
def contract (φ : Formula) : Formula :=
  bif decide ((strips (enc φ) φ).2 = 1) then φ else
    .neg (.ex (.neg (ballsB 0 (strips (enc φ) φ).2 (strips (enc φ) φ).1)))

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem primrec_contract : Primrec contract :=
  Primrec.cond (Primrec.eq.decide.comp (Primrec.snd.comp primrec_strips) (Primrec.const 1))
    Primrec.id (primrec_neg.comp (primrec_ex.comp (primrec_neg.comp
      (primrec_balls.comp (Primrec.snd.comp primrec_strips) (Primrec.fst.comp primrec_strips)))))

#print axioms Bridge2.primrec_contract

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem strips_enc {δ : Formula} (h : IsD0 δ) (k : ℕ) :
    strips (enc (allI k δ)) (allI k δ) = (δ, k) := by
  have := le_enc_allI k δ
  rw [strips_allI h, show k - enc (allI k δ) = 0 by omega, min_eq_right this]
  rfl

#print axioms Bridge2.strips_enc

/-- The contraction of a closed Π₁ formula is a Π₁ sentence of the repository, and it has the same
truth value. -/
theorem contract_spec {k : ℕ} {δ : Formula} (hd : IsD0 δ) (hc : (allI k δ).ClosedBelow 0) :
    IsPi1 (contract (allI k δ)) ∧ (Sat ρ₀ (contract (allI k δ)) ↔ Sat ρ₀ (allI k δ)) := by
  rw [closedBelow_allI, Nat.zero_add] at hc
  simp only [contract, strips_enc hd]
  by_cases h1 : k = 1
  · subst h1
    simp only [decide_true, Bool.cond_true, and_true]
    exact ⟨δ, hd, hc, rfl⟩
  · simp only [h1, decide_false, Bool.cond_false]
    refine ⟨⟨_, isD0_ballsB hd k 0, closedBelow_ballsB k 0 (closedBelow_mono hc (by omega)), rfl⟩, ?_⟩
    have hcongr : ∀ (w : Fin k → ℕ) (x : ℕ), Sat (prep k w (scons x ρ₀)) δ ↔ Sat (prep k w ρ₀) δ :=
      fun w x => Formula.sat_congr hc fun i hi => by simp [prep, hi]
    simp only [sat_allI, sat_neg, sat_ex, not_exists, not_not, sat_ballsB δ k 0, hcongr]
    constructor
    · intro h w
      refine h (∑ i, w i) w fun i => ?_
      show w i ≤ ∑ j, w j
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
    · intro h x w _; exact h w

#print axioms Bridge2.contract_spec

-- Auxiliary lemma for the Π₁ formulas (Lemma 11).
theorem contract_of_isPi1 {θ : Formula} (h : IsPi1 θ) : contract θ = θ := by
  obtain ⟨δ, hd, -, rfl⟩ := h
  have := strips_enc hd 1
  simp only [allI] at this
  simp only [contract, this, decide_true, Bool.cond_true]

#print axioms Bridge2.contract_of_isPi1

/-- From an enumeration of the specification: an enumeration of the Π₁ sentences in the sense of
the repository, with the same truth values. -/
theorem exists_pi1Enum (E : ArithmeticEnumeration) :
    ∃ P : Pi1Enum, ∀ n, Sat ρ₀ (P.φ n) ↔ TrueInNat (E.piOne n) := by
  obtain ⟨x, hx, hraw⟩ := exists_raw E.piOneCode_computable E.piOneCode_correct
  have hun : ∀ n, unR (x n) = un (E.piOne n) := fun n => by rw [unR, hraw]
  have hform : ∀ n, ∃ k δ, IsD0 δ ∧ un (E.piOne n) = allI k δ := fun n =>
    (spec_isPiOneFormula_iff _).1 (E.piOne_is_piOne n)
  have hcl : ∀ n, (un (E.piOne n)).ClosedBelow 0 := fun n =>
    (spec_isArithSentence_iff _).1 (E.piOne_is_sentence n)
  refine ⟨⟨fun n => contract (unR (x n)),
    (primrec_contract.comp primrec_unR).to_comp.comp hx, fun n => ?_, fun θ hθ => ?_⟩, fun n => ?_⟩
  · obtain ⟨k, δ, hd, h⟩ := hform n
    have hc := hcl n
    simp only [hun, h] at hc ⊢
    exact (contract_spec hd hc).1
  · obtain ⟨φ, hφ⟩ := un_surj θ
    obtain ⟨n, hn⟩ := E.piOne_complete φ ((spec_isArithSentence_iff _).2 (hφ ▸ hθ.closed))
      ((spec_isPiOneFormula_iff _).2 (by
        obtain ⟨δ, hd, -, h⟩ := hθ
        exact ⟨1, δ, hd, by rw [hφ, h]; rfl⟩))
    refine ⟨n, ?_⟩
    simp only [hun, hn, hφ]
    exact contract_of_isPi1 hθ
  · obtain ⟨k, δ, hd, h⟩ := hform n
    have hc := hcl n
    rw [spec_trueInNat_iff]
    simp only [hun, h] at hc ⊢
    exact (contract_spec hd hc).2

#print axioms Bridge2.exists_pi1Enum

/-- The enumeration of `exists_pi1Enum`. -/
noncomputable def pi1Of (E : ArithmeticEnumeration) : Pi1Enum := Classical.choose (exists_pi1Enum E)

-- Auxiliary lemma for the bridge of the arithmetic part (Lemma 11, Proposition 12).
theorem sat_pi1Of (E : ArithmeticEnumeration) (n : ℕ) :
    Sat ρ₀ ((pi1Of E).φ n) ↔ TrueInNat (E.piOne n) := Classical.choose_spec (exists_pi1Enum E) n

#print axioms Bridge2.sat_pi1Of

/-! ## Bridges of the definitions of Lemma 11 and Proposition 12 -/

/-- The set of indices of true Π₁ sentences. -/
theorem spec_truePiOneIndices_eq (E : ArithmeticEnumeration) :
    TruePiOneIndices E = (pi1Of E).T := by
  ext n; exact (sat_pi1Of E n).symm

#print axioms Bridge2.spec_truePiOneIndices_eq

/-- “Decidable” is Mathlib's `ComputablePred`. -/
theorem spec_decidableSet_iff (S : Set ℕ) : DecidableSet S ↔ ComputablePred (· ∈ S) := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ComputablePred.computable_iff.2 ⟨d, hd, funext fun n => propext (h n).symm⟩
  · intro h
    obtain ⟨d, hd, h⟩ := ComputablePred.computable_iff.1 h
    exact ⟨d, hd, fun n => (iff_of_eq (congrFun h n)).symm⟩

#print axioms Bridge2.spec_decidableSet_iff

/-- “Enumerable” is Mathlib's `REPred`. -/
theorem spec_enumerableSet_iff (S : Set ℕ) : EnumerableSet S ↔ REPred (· ∈ S) := by
  constructor
  · rintro ⟨e, he, h⟩
    have hq : Computable₂ fun (n k : ℕ) => decide (e k = some n) :=
      Primrec.eq.decide.to_comp.comp (he.comp Computable.snd)
        (Computable.option_some.comp Computable.fst)
    refine (Partrec.rfind (p := fun (n k : ℕ) => Part.some (decide (e k = some n)))
      hq.partrec.to₂).dom_re.of_eq fun n => ?_
    rw [h]
    exact Nat.rfind_dom'.trans ⟨fun ⟨k, hk, _⟩ => ⟨k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨k, by simpa using hk,
      fun _ => trivial⟩⟩
  · intro h
    have h1 : Partrec fun n => (Part.assert (n ∈ S) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
      Partrec.map h (Computable.const 0).to₂
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 h1)
    have hS : ∀ n, n ∈ S ↔ ∃ s, (Nat.Partrec.Code.evaln s c n).isSome = true := fun n => by
      have : n ∈ S ↔ (c.eval n).Dom := by
        rw [hc]
        exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
      rw [this, Part.dom_iff_mem]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 ha
        exact ⟨s, Option.isSome_iff_exists.2 ⟨a, hs⟩⟩
      · rintro ⟨s, hs⟩
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
        exact ⟨a, Nat.Partrec.Code.evaln_sound ha⟩
    refine ⟨fun k => bif (Nat.Partrec.Code.evaln k.unpair.1 c k.unpair.2).isSome then
      some k.unpair.2 else none, ?_, fun n => ?_⟩
    · have hn : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp Primrec.unpair
      exact (Primrec.cond (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const c)) hn)))
        (Primrec.option_some.comp hn) (Primrec.const none)).to_comp
    · rw [hS]
      constructor
      · rintro ⟨s, hs⟩; exact ⟨Nat.pair s n, by simp [hs]⟩
      · rintro ⟨k, hk⟩
        cases hv : (Nat.Partrec.Code.evaln k.unpair.1 c k.unpair.2).isSome with
        | false => simp [hv] at hk
        | true =>
          simp only [hv, Bool.cond_true, Option.some.injEq] at hk
          exact ⟨k.unpair.1, hk ▸ hv⟩

#print axioms Bridge2.spec_enumerableSet_iff

/-- H1 of the specification is H1 of the repository. -/
theorem spec_H1_eq (E : ArithmeticEnumeration) : _root_.H1 E = CantorSpace.H1 (pi1Of E).R := by
  ext ω
  rw [Pi1Enum.mem_H1_iff]
  exact forall_congr' fun n => by rw [sat_pi1Of]

#print axioms Bridge2.spec_H1_eq

/-- H2 of the specification is H2 of the repository. -/
theorem spec_H2_eq (E : ArithmeticEnumeration) : _root_.H2 E = CantorSpace.H2 (pi1Of E).R := by
  ext ω
  rw [Pi1Enum.mem_H2_iff]
  exact forall_congr' fun n => by rw [sat_pi1Of]

#print axioms Bridge2.spec_H2_eq

/-- H3 of the specification is H3 of the repository. -/
theorem spec_H3_eq (E : ArithmeticEnumeration) : _root_.H3 E = CantorSpace.H3 (pi1Of E).R := by
  ext ω
  rw [Pi1Enum.mem_H3_iff]
  simp only [_root_.H3, _root_.H1, _root_.H2, Set.mem_inter_iff, Set.mem_ofPred_eq, sat_pi1Of]
  exact ⟨fun h n => ⟨h.1 n, h.2 n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

#print axioms Bridge2.spec_H3_eq

/-! ## An enumeration exists -/

/-- A computable predicate with infinitely many elements has a computable enumeration without
repetition. -/
theorem exists_enum {p : ℕ → Bool} (hp : Computable p) (hinf : (Set.ofPred fun m => p m = true).Infinite) :
    ∃ e : ℕ → ℕ, Computable e ∧ Function.Injective e ∧ (∀ n, p (e n) = true) ∧
      ∀ m, p m = true → ∃ n, e n = m := by
  classical
  let cnt : ℕ → ℕ := fun m => (List.range m).countP p
  have hcnt : ∀ m, cnt m = Nat.count (fun m => p m = true) m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.count_succ, ← ih]
      simp only [cnt, List.range_succ, List.countP_append]
      by_cases h : p m = true <;> simp [h]
  have hc : Computable cnt :=
    CantorSpace.computable_list_countP Primrec.list_range.to_comp (hp.comp Computable.snd).to₂
  have hex : ∀ n, ∃ m, p m = true ∧ cnt m = n := fun n =>
    ⟨Nat.nth (fun m => p m = true) n, Nat.nth_mem_of_infinite hinf n,
      by rw [hcnt, Nat.count_nth_of_infinite hinf]⟩
  have hq : Computable₂ fun (n m : ℕ) => p m && decide (cnt m = n) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp (hp.comp Computable.snd)
      (Primrec.eq.decide.to_comp.comp (hc.comp Computable.snd) Computable.fst)
  have key : ∀ n m, (p m && decide (cnt m = n)) = decide (p m = true ∧ cnt m = n) := fun n m => by
    cases p m <;> simp
  refine ⟨fun n => Nat.find (hex n), ?_, fun a b h => ?_, fun n => (Nat.find_spec (hex n)).1,
    fun m hm => ⟨cnt m, ?_⟩⟩
  · refine (Partrec.rfind (p := fun (n m : ℕ) => Part.some (p m && decide (cnt m = n)))
      hq.partrec.to₂).of_eq fun n => Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩)
    · rw [Part.mem_some_iff, key, eq_comm, decide_eq_true_iff]; exact Nat.find_spec (hex n)
    · rw [Part.mem_some_iff, key, eq_comm, decide_eq_false_iff_not]; exact Nat.find_min (hex n) hk
  · have ha := (Nat.find_spec (hex a)).2
    have hb := (Nat.find_spec (hex b)).2
    simp only at h
    rw [← ha, ← hb, h]
  · have h := Nat.find_spec (hex (cnt m))
    have h2 := h.2
    rw [hcnt, hcnt] at h2
    rcases lt_trichotomy (Nat.find (hex (cnt m))) m with hab | hab | hab
    · exact absurd h2 (Nat.count_strict_mono h.1 hab).ne
    · exact hab
    · exact absurd h2 (Nat.count_strict_mono hm hab).ne'

#print axioms Bridge2.exists_enum

/-- A raw tree of ∀x φ. -/
def rawAll (x : ℕ) (φ : Formula) : Formula := .neg (.and (mk x) (.neg φ))

-- Auxiliary lemma for the existence of an enumeration (Lemma 11, Proposition 12).
theorem raw_rawAll (x : ℕ) (φ : Formula) : raw (rawAll x φ) = arithForall x (raw φ) := by
  simp [rawAll, raw, arithForall, show tag (mk x) = 4 by simp [mk]]

#print axioms Bridge2.raw_rawAll

/-- The n-th Π₁ sentence: n codes a list of variables and the raw tree of a bounded formula; if the
result is not a sentence, it is replaced by 0 = 0. -/
def piRaw (n : ℕ) : Formula :=
  let y := (Denumerable.ofNat (List ℕ) n.unpair.1).foldr rawAll (dec n.unpair.2)
  bif d0b (unR (dec n.unpair.2)) && cb 0 (unR y) then y else .eq .zero .zero

-- Auxiliary lemma for the existence of an enumeration (Lemma 11, Proposition 12).
theorem primrec_piRaw : Primrec piRaw := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hδ : Primrec fun n : ℕ => dec n.unpair.2 := primrec_dec.comp (Primrec.snd.comp Primrec.unpair)
  have hmk : Primrec mk := primrec_ex.comp (primrec_eq.comp Term.primrec_var (Primrec.const _))
  have hall : Primrec₂ rawAll :=
    primrec_neg.comp (primrec_and.comp (hmk.comp Primrec.fst) (primrec_neg.comp Primrec.snd))
  have hy : Primrec fun n : ℕ =>
      (Denumerable.ofNat (List ℕ) n.unpair.1).foldr rawAll (dec n.unpair.2) :=
    Primrec.list_foldr ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)) hδ
      (hall.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.cond (hand.comp (primrec_d0b.comp (primrec_unR.comp hδ))
    (primrec_cb.comp (Primrec.const ()) (Primrec.pair (primrec_unR.comp hy) (Primrec.const 0)))) hy
    (Primrec.const _)

#print axioms Bridge2.primrec_piRaw

/-- An `ArithmeticEnumeration` exists. -/
theorem nonempty_enumeration : Nonempty ArithmeticEnumeration := by
  classical
  -- the sentences: canonical raw trees of closed formulas, in increasing order
  let p : ℕ → Bool := fun m => decide (can (dec m) = dec m) && cb 0 (unR (dec m))
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hp : Primrec p := hand.comp (Primrec.eq.decide.comp (primrec_can.comp primrec_dec) primrec_dec)
    (primrec_cb.comp (Primrec.const ()) (Primrec.pair (primrec_unR.comp primrec_dec)
      (Primrec.const 0)))
  have hprep : ∀ φ, IsArithSentence φ → p (enc (rep φ)) = true := fun φ h => by
    simp only [p, dec_enc, can, unR, raw_rep, decide_true, Bool.true_and, Formula.cb_iff]
    exact (spec_isArithSentence_iff φ).1 h
  have hinf : (Set.ofPred fun m => p m = true).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => enc (rep (.eq .zero (arithNumeral k)))) (fun a b h => ?_) fun k => ?_
    · have h1 := congrArg dec h
      simp only [dec_enc] at h1
      have h2 := congrArg raw h1
      simp only [raw_rep, ArithFormula.eq.injEq, true_and] at h2
      have hv : ∀ k, (arithNumeral k).eval standardArithmetic (fun _ => (0 : ℕ)) = (k : ℕ) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp only [arithNumeral, ArithTerm.eval, ih]; rfl
      rw [← hv a, ← hv b, h2]
    · refine hprep _ ?_
      have hf : ∀ k, (arithNumeral k).freeVars = ∅ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simpa [arithNumeral, ArithTerm.freeVars] using ih
      simp [IsArithSentence, ArithFormula.freeVars, ArithTerm.freeVars, hf]
  obtain ⟨e, he, hinj, hmem, honto⟩ := exists_enum hp.to_comp hinf
  have hmem' : ∀ n, can (dec (e n)) = dec (e n) ∧ (unR (dec (e n))).ClosedBelow 0 := fun n => by
    simpa [p, Formula.cb_iff] using hmem n
  have hpi : ∀ n, IsArithSentence (raw (piRaw n)) ∧ IsPiOneFormula (raw (piRaw n)) := by
    intro n
    simp only [piRaw]
    set l := Denumerable.ofNat (List ℕ) n.unpair.1
    set δ := dec n.unpair.2
    cases hb : d0b (unR δ) && cb 0 (unR (l.foldr rawAll δ)) with
    | false =>
      simp only [Bool.cond_false, raw, nt]
      exact ⟨by simp [IsArithSentence, ArithFormula.freeVars, ArithTerm.freeVars],
        .bounded (.eq _ _)⟩
    | true =>
      simp only [Bool.cond_true]
      rw [Bool.and_eq_true, Formula.cb_iff, d0b_iff] at hb
      refine ⟨(spec_isArithSentence_iff _).2 hb.2, ?_⟩
      have h0 : IsPiOneFormula (raw δ) := .bounded ((spec_isBoundedFormula_iff _).2 hb.1)
      clear_value l
      clear hb
      induction l with
      | nil => exact h0
      | cons x l ih =>
        rw [List.foldr_cons, raw_rawAll]
        exact .forall ih
  refine ⟨{
    sentence := fun n => raw (dec (e n))
    sentenceCode := fun n => rawCode (dec (e n))
    sentenceCode_computable := (primrec_rawCode.comp primrec_dec).to_comp.comp he
    sentenceCode_correct := fun n => Encodable.encodek _
    sentence_injective := fun a b h => hinj ?_
    sentence_is_sentence := fun n => (spec_isArithSentence_iff _).2 (hmem' n).2
    sentence_complete := fun φ hφ => ?_
    piOne := fun n => raw (piRaw n)
    piOneCode := fun n => rawCode (piRaw n)
    piOneCode_computable := (primrec_rawCode.comp primrec_piRaw).to_comp
    piOneCode_correct := fun n => Encodable.encodek _
    piOne_is_sentence := fun n => (hpi n).1
    piOne_is_piOne := fun n => (hpi n).2
    piOne_complete := fun φ hφ h1 => ?_ }⟩
  · have := congrArg rep h
    simp only at this
    change can (dec (e a)) = can (dec (e b)) at this
    rw [(hmem' a).1, (hmem' b).1] at this
    rw [← enc_dec (e a), this, enc_dec]
  · obtain ⟨n, hn⟩ := honto _ (hprep φ hφ)
    exact ⟨n, by simp only [hn, dec_enc, raw_rep]⟩
  · have hdec : ∃ (l : List ℕ) (δ : ArithFormula), IsBoundedFormula δ ∧ φ = l.foldr arithForall δ := by
      clear hφ
      induction h1 with
      | @bounded φ h => exact ⟨[], φ, h, rfl⟩
      | @«forall» x φ _ ih =>
        obtain ⟨l, δ, hδ, h⟩ := ih
        exact ⟨x :: l, δ, hδ, by rw [h]; rfl⟩
    obtain ⟨l, δ, hδ, h⟩ := hdec
    have hfold : raw (l.foldr rawAll (rep δ)) = φ := by
      rw [h]
      clear h
      induction l with
      | nil => exact raw_rep δ
      | cons x l ih => rw [List.foldr_cons, raw_rawAll, ih]; rfl
    refine ⟨Nat.pair (Encodable.encode l) (enc (rep δ)), ?_⟩
    have hb : (d0b (unR (rep δ)) && cb 0 (unR (l.foldr rawAll (rep δ)))) = true := by
      rw [Bool.and_eq_true, Formula.cb_iff, d0b_iff, unR, unR, hfold, raw_rep]
      exact ⟨(spec_isBoundedFormula_iff _).1 hδ, (spec_isArithSentence_iff _).1 hφ⟩
    simp only [piRaw, Nat.unpair_pair, Denumerable.ofNat_encode, dec_enc, hb, Bool.cond_true, hfold]

#print axioms Bridge2.nonempty_enumeration

end Bridge2
