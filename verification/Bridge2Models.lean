import Bridge2Arith

/-!
# H4 of the specification: complete, consistent extensions of PA

The specification defines derivability with all semantic validities as logical axioms
(`ArithDerivable`). So the bridge goes through models:

* `mem_H4_of_model`: the theory of a model of PA belongs to H4;
* `exists_diagram_iff`: ω ∈ H4 exactly when there is a sequence v (a Henkin diagram) such that v and
  ω satisfy a computable list of finite clauses;
* hence H4 is effectively refutable with certainty (compactness), every element of H4 is the theory
  of a model of PA (the term model of v), and H4 excludes every machine (by the soundness of the
  repository's PA calculus in that model and Rosser's argument, `H4_excludes`).
-/

open Describability Describability.Formula Describability.PAEquiv

namespace Bridge2

variable {M : ArithStructure}

/-! ## Substitution in an arbitrary structure -/

/-- The valuation after `Formula.sb`. -/
def sbM (M : ArithStructure) (t₀ : Term) (d k : ℕ) (ρ : ℕ → M.Carrier) : ℕ → M.Carrier := fun i =>
  if i < k then ρ i else if i = k then evM M (fun j => ρ (j + k)) t₀ else ρ (i - 1 + d)

-- Auxiliary lemma for row H4 of Proposition 12.
theorem evM_sb (t₀ : Term) (d k : ℕ) (ρ : ℕ → M.Carrier) (t : Term) :
    evM M ρ (Term.sb t₀ d k t) = evM M (sbM M t₀ d k ρ) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Term.sb, evM, ih]
  | add a b iha ihb => simp [Term.sb, evM, iha, ihb]
  | mul a b iha ihb => simp [Term.sb, evM, iha, ihb]
  | var i =>
    simp only [Term.sb, Term.sbVar, sbM, evM]
    by_cases h1 : i < k
    · simp [h1, evM]
    · by_cases h2 : i = k
      · simp [h2, Term.shiftT, evM_rename, Function.comp_def]
      · simp [h1, h2, evM]

#print axioms Bridge2.evM_sb

-- Auxiliary lemma for row H4 of Proposition 12.
theorem sbM_succ (t₀ : Term) (d k : ℕ) (a : M.Carrier) (ρ : ℕ → M.Carrier) :
    sbM M t₀ d (k + 1) (gcons a ρ) = gcons a (sbM M t₀ d k ρ) := by
  funext i
  cases i with
  | zero => simp [sbM, gcons]
  | succ i =>
    simp only [sbM, gcons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    by_cases h1 : i < k
    · simp [h1]
    · by_cases h2 : i = k
      · subst h2; simp
      · simp only [h1, h2, ite_false]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [show i' + 1 + 1 - 1 + d = (i' + d) + 1 by omega, show i' + 1 - 1 + d = i' + d by omega]

#print axioms Bridge2.sbM_succ

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_sb (t₀ : Term) (d k : ℕ) (ρ : ℕ → M.Carrier) (φ : Formula) :
    SatM M ρ (Formula.sb t₀ d k φ) ↔ SatM M (sbM M t₀ d k ρ) φ := by
  induction φ generalizing k ρ with
  | eq a b => simp [Formula.sb, SatM, evM_sb]
  | lt a b => simp [Formula.sb, SatM, evM_sb]
  | neg φ ih => simp [Formula.sb, SatM, ih]
  | and φ ψ ihφ ihψ => simp [Formula.sb, SatM, ihφ, ihψ]
  | ex φ ih => simp [Formula.sb, SatM, ih, sbM_succ]

#print axioms Bridge2.satM_sb

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_subst0 (t : Term) (φ : Formula) (ρ : ℕ → M.Carrier) :
    SatM M ρ (subst0 t φ) ↔ SatM M (gcons (evM M ρ t) ρ) φ := by
  rw [subst0, satM_sb]
  have : sbM M t 0 0 ρ = gcons (evM M ρ t) ρ := by
    funext i; cases i <;> simp [sbM, gcons]
  rw [this]

#print axioms Bridge2.satM_subst0

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_shift (φ : Formula) (a : M.Carrier) (ρ : ℕ → M.Carrier) :
    SatM M (gcons a ρ) (shift φ) ↔ SatM M ρ φ := by
  rw [shift, satM_sb]
  have : sbM M (.var 1) 2 0 (gcons a ρ) = ρ := by
    funext i; cases i <;> simp [sbM, evM, gcons]
  rw [this]

#print axioms Bridge2.satM_shift

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_substS (φ : Formula) (a : M.Carrier) (ρ : ℕ → M.Carrier) :
    SatM M (gcons a ρ) (substS φ) ↔ SatM M (gcons (M.succ a) ρ) φ := by
  rw [substS, satM_sb]
  have : sbM M (.succ (.var 0)) 1 0 (gcons a ρ) = gcons (M.succ a) ρ := by
    funext i; cases i <;> simp [sbM, evM, gcons]
  rw [this]

#print axioms Bridge2.satM_substS

-- Auxiliary lemma for row H4 of Proposition 12.
theorem evM_congr {ρ ρ' : ℕ → M.Carrier} (t : Term) (h : ∀ i, OccT i t → ρ i = ρ' i) :
    evM M ρ t = evM M ρ' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evM, ih h]
  | add a b ih1 ih2 => simp only [evM, ih1 fun i hi => h i (Or.inl hi),
      ih2 fun i hi => h i (Or.inr hi)]
  | mul a b ih1 ih2 => simp only [evM, ih1 fun i hi => h i (Or.inl hi),
      ih2 fun i hi => h i (Or.inr hi)]
  | var i => exact h i rfl

#print axioms Bridge2.evM_congr

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_congr {ρ ρ' : ℕ → M.Carrier} (φ : Formula) (h : ∀ i, Occ i φ → ρ i = ρ' i) :
    SatM M ρ φ ↔ SatM M ρ' φ := by
  induction φ generalizing ρ ρ' with
  | eq a b => simp only [SatM, evM_congr a fun i hi => h i (Or.inl hi),
      evM_congr b fun i hi => h i (Or.inr hi)]
  | lt a b => simp only [SatM, evM_congr a fun i hi => h i (Or.inl hi),
      evM_congr b fun i hi => h i (Or.inr hi)]
  | neg φ ih => simp only [SatM, ih h]
  | and φ ψ ih1 ih2 => simp only [SatM, ih1 fun i hi => h i (Or.inl hi),
      ih2 fun i hi => h i (Or.inr hi)]
  | ex φ ih =>
    simp only [SatM]
    refine exists_congr fun a => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i hi

#print axioms Bridge2.satM_congr

/-- The truth of a sentence does not depend on the valuation. -/
theorem holds_sentence {φ : ArithFormula} (h : IsArithSentence φ) (ρ ρ' : ℕ → M.Carrier) :
    φ.Holds M ρ ↔ φ.Holds M ρ' := by
  rw [holds_iff, holds_iff]
  refine satM_congr _ fun i hi => ?_
  have := (mem_freeVars i φ).2 hi
  rw [h] at this
  exact absurd this (Finset.notMem_empty i)

#print axioms Bridge2.holds_sentence

/-! ## Models of PA -/

/-- The axioms of PA, stated about the structure itself. The induction scheme speaks about the
formulas of the repository, with parameters. -/
structure ModelsPA (M : ArithStructure) : Prop where
  q1 : ∀ a, M.succ a ≠ M.zero
  q2 : ∀ a b, M.succ a = M.succ b → a = b
  q3 : ∀ a, M.add a M.zero = a
  q4 : ∀ a b, M.add a (M.succ b) = M.succ (M.add a b)
  q5 : ∀ a, M.mul a M.zero = M.zero
  q6 : ∀ a b, M.mul a (M.succ b) = M.add (M.mul a b) a
  lt : ∀ a b, M.lt a b ↔ ∃ c, M.add a (M.succ c) = b
  ind : ∀ (φ : Formula) (ρ : ℕ → M.Carrier), SatM M (gcons M.zero ρ) φ →
    (∀ a, SatM M (gcons a ρ) φ → SatM M (gcons (M.succ a) ρ) φ) → ∀ a, SatM M (gcons a ρ) φ

/-- The induction axiom of the repository's textbook PA. -/
def indAx (φ : Formula) : Formula :=
  imp (and (subst0 .zero φ) (all (imp φ (substS φ)))) (all φ)

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_imp (ρ : ℕ → M.Carrier) (φ ψ : Formula) :
    SatM M ρ (imp φ ψ) ↔ (SatM M ρ φ → SatM M ρ ψ) := by
  simp only [imp, Formula.or, SatM]; tauto

#print axioms Bridge2.satM_imp

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_all (ρ : ℕ → M.Carrier) (φ : Formula) :
    SatM M ρ (all φ) ↔ ∀ a, SatM M (gcons a ρ) φ := by
  simp only [all, SatM, not_exists, not_not]

#print axioms Bridge2.satM_all

-- Auxiliary lemma for row H4 of Proposition 12.
theorem satM_indAx (ρ : ℕ → M.Carrier) (φ : Formula) :
    SatM M ρ (indAx φ) ↔ (SatM M (gcons M.zero ρ) φ →
      (∀ a, SatM M (gcons a ρ) φ → SatM M (gcons (M.succ a) ρ) φ) → ∀ a, SatM M (gcons a ρ) φ) := by
  simp only [indAx, satM_imp, SatM, satM_all, satM_subst0, satM_substS, evM, and_imp]

#print axioms Bridge2.satM_indAx

/-- The non-induction axioms of the repository's PA hold in M (in one valuation) exactly when M has
the corresponding properties. -/
theorem satM_hAx (ρ : ℕ → M.Carrier) : (∀ φ ∈ hAx, SatM M ρ φ) ↔
    (∀ a, M.succ a ≠ M.zero) ∧ (∀ a b, M.succ a = M.succ b → a = b) ∧
    (∀ a, M.add a M.zero = a) ∧ (∀ a b, M.add a (M.succ b) = M.succ (M.add a b)) ∧
    (∀ a, M.mul a M.zero = M.zero) ∧ (∀ a b, M.mul a (M.succ b) = M.add (M.mul a b) a) ∧
    (∀ a b, M.lt a b ↔ ∃ c, M.add a (M.succ c) = b) := by
  simp only [hAx, baseAx, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const, and_true, ltDef,
    PAEquiv.iff, satM_all, satM_imp, SatM, evM, gcons, ne_eq, iff_iff_implies_and_implies]

#print axioms Bridge2.satM_hAx

/-- Soundness of the repository's textbook PA in every model. -/
theorem hprov_sound (hM : ModelsPA M) {φ : Formula} (h : HProv φ) : ∀ ρ, SatM M ρ φ := by
  induction h with
  | prop h => intro ρ; cases h <;> simp only [satM_imp, SatM] <;> tauto
  | allInst φ t => intro ρ; rw [satM_imp, satM_all, satM_subst0]; exact fun h => h _
  | allImp ψ φ =>
    intro ρ
    simp only [satM_imp, satM_all, satM_shift]
    exact fun h h1 a => h a h1
  | exAll φ => intro ρ; simp only [satM_imp, satM_all, SatM]; push Not; exact id
  | allEx φ => intro ρ; simp only [satM_imp, satM_all, SatM]; push Not; exact id
  | refl t => intro ρ; rfl
  | leib s t φ =>
    intro ρ
    simp only [satM_imp, satM_subst0, SatM]
    intro h; rw [h]; exact id
  | nonlog h => exact fun ρ => (satM_hAx ρ).2 ⟨hM.q1, hM.q2, hM.q3, hM.q4, hM.q5, hM.q6, hM.lt⟩ _ h
  | ind φ => exact fun ρ => (satM_indAx ρ φ).2 (hM.ind φ ρ)
  | mp _ _ ih1 ih2 => exact fun ρ => (satM_imp ρ _ _).1 (ih1 ρ) (ih2 ρ)
  | gen _ ih => exact fun ρ => (satM_all ρ _).2 fun a => ih _

#print axioms Bridge2.hprov_sound

/-- Soundness of the repository's sequent calculus in every model of PA. -/
theorem prov_soundM (hM : ModelsPA M) {Γ : List Formula} (h : Prov Γ) (ρ : ℕ → M.Carrier) :
    ∃ φ ∈ Γ, SatM M ρ φ := by
  have h1 : SatM M ρ (disj Γ) := hprov_sound hM ((prov_iff_hs Γ).1 h) ρ
  clear h
  induction Γ with
  | nil => simp [disj, bot, SatM] at h1
  | cons φ Γ ih =>
    have h2 : SatM M ρ φ ∨ SatM M ρ (disj Γ) := by
      have : disj (φ :: Γ) = Formula.or φ (disj Γ) := rfl
      rw [this] at h1
      simp only [Formula.or, SatM] at h1
      tauto
    rcases h2 with h2 | h2
    · exact ⟨φ, by simp, h2⟩
    · obtain ⟨ψ, hψ, h3⟩ := ih h2; exact ⟨ψ, by simp [hψ], h3⟩

#print axioms Bridge2.prov_soundM

/-! ## The axioms of the specification -/

-- Auxiliary lemma for row H4 of Proposition 12.
theorem holds_forall (ρ : ℕ → M.Carrier) (x : ℕ) (φ : ArithFormula) :
    (arithForall x φ).Holds M ρ ↔ ∀ a, φ.Holds M (Function.update ρ x a) := by
  simp only [arithForall, ArithFormula.Holds, not_exists, not_not]

#print axioms Bridge2.holds_forall

-- Auxiliary lemma for row H4 of Proposition 12.
theorem holds_imp (ρ : ℕ → M.Carrier) (φ ψ : ArithFormula) :
    (arithImp φ ψ).Holds M ρ ↔ (φ.Holds M ρ → ψ.Holds M ρ) := by
  simp only [arithImp, ArithFormula.Holds]; tauto

#print axioms Bridge2.holds_imp

/-- A formula is true in every valuation exactly when its universal closure is. -/
theorem holds_close (φ : ArithFormula) :
    (∀ ρ, (closeArithFormula φ).Holds M ρ) ↔ ∀ ρ, φ.Holds M ρ := by
  rw [closeArithFormula]
  generalize List.range φ.varBound = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, ← ih]
    simp only [holds_forall]
    exact ⟨fun h ρ => by simpa using h ρ (ρ x), fun h ρ a => h _⟩

#print axioms Bridge2.holds_close

-- Auxiliary lemma for row H4 of Proposition 12.
theorem lt_varBoundT {x : ℕ} (t : ArithTerm) (h : x ∈ t.freeVars) : x < t.varBound := by
  induction t with
  | var y => simp only [ArithTerm.freeVars, Finset.mem_singleton] at h; simp [ArithTerm.varBound, h]
  | zero => simp [ArithTerm.freeVars] at h
  | succ t ih => exact ih h
  | add a b ih1 ih2 =>
    simp only [ArithTerm.freeVars, Finset.mem_union] at h
    exact lt_max_iff.2 (h.imp ih1 ih2)
  | mul a b ih1 ih2 =>
    simp only [ArithTerm.freeVars, Finset.mem_union] at h
    exact lt_max_iff.2 (h.imp ih1 ih2)

#print axioms Bridge2.lt_varBoundT

-- Auxiliary lemma for row H4 of Proposition 12.
theorem lt_varBound {x : ℕ} (φ : ArithFormula) (h : x ∈ φ.freeVars) : x < φ.varBound := by
  induction φ with
  | eq a b =>
    simp only [ArithFormula.freeVars, Finset.mem_union] at h
    exact lt_max_iff.2 (h.imp (lt_varBoundT a) (lt_varBoundT b))
  | lt a b =>
    simp only [ArithFormula.freeVars, Finset.mem_union] at h
    exact lt_max_iff.2 (h.imp (lt_varBoundT a) (lt_varBoundT b))
  | neg φ ih => exact ih h
  | and φ ψ ih1 ih2 =>
    simp only [ArithFormula.freeVars, Finset.mem_union] at h
    exact lt_max_iff.2 (h.imp ih1 ih2)
  | «exists» y φ ih =>
    simp only [ArithFormula.freeVars, Finset.mem_erase] at h
    exact lt_max_iff.2 (Or.inr (ih h.2))

#print axioms Bridge2.lt_varBound

/-- The universal closure is a sentence. -/
theorem isArithSentence_close (φ : ArithFormula) : IsArithSentence (closeArithFormula φ) := by
  have key : ∀ (l : List ℕ) (x : ℕ), x ∈ (l.foldr arithForall φ).freeVars → x ∈ φ.freeVars ∧ x ∉ l := by
    intro l
    induction l with
    | nil => intro x h; exact ⟨h, by simp⟩
    | cons y l ih =>
      intro x h
      simp only [List.foldr_cons, arithForall, ArithFormula.freeVars, Finset.mem_erase] at h
      have := ih x h.2
      exact ⟨this.1, by simp [h.1, this.2]⟩
  rw [IsArithSentence, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have := key _ x hx
  exact this.2 (List.mem_range.2 (lt_varBound φ this.1))

#print axioms Bridge2.isArithSentence_close

/-- Every axiom of PA in the specification is a sentence. -/
theorem isArithSentence_of_mem_PA {φ : ArithFormula} (h : φ ∈ PA) : IsArithSentence φ := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact isArithSentence_close _

#print axioms Bridge2.isArithSentence_of_mem_PA

-- Auxiliary lemma for row H4 of Proposition 12.
theorem eval_subst (ρ : ℕ → M.Carrier) (x : ℕ) (r t : ArithTerm) :
    (t.subst x r).eval M ρ = t.eval M (Function.update ρ x (r.eval M ρ)) := by
  induction t with
  | var y => by_cases h : y = x <;> simp [ArithTerm.subst, ArithTerm.eval, h]
  | zero => rfl
  | succ t ih => simp [ArithTerm.subst, ArithTerm.eval, ih]
  | add a b ih1 ih2 => simp [ArithTerm.subst, ArithTerm.eval, ih1, ih2]
  | mul a b ih1 ih2 => simp [ArithTerm.subst, ArithTerm.eval, ih1, ih2]

#print axioms Bridge2.eval_subst

/-- The substitution lemma for the specification's substitution, when at most the replaced variable
occurs in the inserted term (so nothing can be captured). -/
theorem holds_subst (x : ℕ) (r : ArithTerm)
    (hr : ∀ (ρ ρ' : ℕ → M.Carrier), ρ x = ρ' x → r.eval M ρ = r.eval M ρ')
    (φ : ArithFormula) (ρ : ℕ → M.Carrier) :
    (φ.subst x r).Holds M ρ ↔ φ.Holds M (Function.update ρ x (r.eval M ρ)) := by
  induction φ generalizing ρ with
  | eq a b => simp [ArithFormula.subst, ArithFormula.Holds, eval_subst]
  | lt a b => simp [ArithFormula.subst, ArithFormula.Holds, eval_subst]
  | neg φ ih => simp [ArithFormula.subst, ArithFormula.Holds, ih]
  | and φ ψ ih1 ih2 => simp [ArithFormula.subst, ArithFormula.Holds, ih1, ih2]
  | «exists» y φ ih =>
    by_cases h : y = x
    · subst h; simp [ArithFormula.subst, ArithFormula.Holds]
    · simp only [ArithFormula.subst, h, ite_false, ArithFormula.Holds, ih]
      refine exists_congr fun a => ?_
      rw [Function.update_comm h, hr (Function.update ρ y a) ρ (by simp [Ne.symm h])]

#print axioms Bridge2.holds_subst

/-- The specification's induction axiom, stated about the structure. -/
theorem holds_induction (φ : ArithFormula) (x : ℕ) :
    (∀ ρ, (arithInductionAxiom φ x).Holds M ρ) ↔ ∀ ρ : ℕ → M.Carrier,
      φ.Holds M (Function.update ρ x M.zero) →
      (∀ a, φ.Holds M (Function.update ρ x a) → φ.Holds M (Function.update ρ x (M.succ a))) →
      ∀ a, φ.Holds M (Function.update ρ x a) := by
  rw [arithInductionAxiom, holds_close]
  refine forall_congr' fun ρ => ?_
  simp only [holds_imp, ArithFormula.Holds, holds_forall, and_imp]
  rw [holds_subst x .zero (fun _ _ _ => rfl)]
  have : ∀ a, (φ.subst x (.succ (.var x))).Holds M (Function.update ρ x a) ↔
      φ.Holds M (Function.update ρ x (M.succ a)) := fun a => by
    rw [holds_subst x _ (fun ρ ρ' h => by simp [ArithTerm.eval, h])]
    simp [ArithTerm.eval]
  simp only [this, ArithTerm.eval]

#print axioms Bridge2.holds_induction

/-- The structures in which the axioms of the specification hold are the models of PA. -/
theorem holds_PA_iff : (∀ φ ∈ PA, ∀ ρ, φ.Holds M ρ) ↔ ModelsPA M := by
  have hρ : ∃ ρ : ℕ → M.Carrier, True := M.nonempty.elim fun a => ⟨fun _ => a, trivial⟩
  constructor
  · intro h
    obtain ⟨ρ, -⟩ := hρ
    have h1 := (holds_close _).1 (h _ (Or.inl ⟨0, rfl⟩)) ρ
    have h2 := (holds_close _).1 (h _ (Or.inr (Or.inl ⟨0, 1, rfl⟩))) ρ
    have h3 := (holds_close _).1 (h _ (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))) ρ
    have h4 := (holds_close _).1 (h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩))))) ρ
    have h5 := (holds_close _).1 (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))))) ρ
    have h6 := (holds_close _).1
      (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩))))))) ρ
    have h7 := fun a b : M.Carrier => (holds_close _).1
      (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩))))))))
      (Function.update (Function.update ρ 0 a) 1 b)
    simp [holds_forall, holds_imp, arithIff, ArithFormula.Holds, ArithTerm.eval] at h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, h2, h3, h4, h5, h6, fun a b => ⟨(h7 a b).1, fun ⟨c, hc⟩ => (h7 a b).2 c hc⟩, ?_⟩
    intro φ σ h0 hs
    obtain ⟨ψ, hψ⟩ := un_surj φ
    have hi := (holds_induction ψ 0).1
      (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, 0, rfl⟩))))))))
      (gcons M.zero σ)
    have hu : ∀ a : M.Carrier, Function.update (gcons M.zero σ) 0 a = gcons a σ := fun a => by
      funext i; cases i <;> simp [gcons]
    simp only [hu, holds_iff, hψ] at hi
    exact hi h0 hs
  · intro hM φ h
    rcases h with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ |
      ⟨x, y, rfl⟩ | ⟨ψ, x, rfl⟩
    · refine (holds_close _).2 fun ρ => ?_
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval] using hM.q1
    · refine (holds_close _).2 fun ρ => ?_
      simp only [holds_forall, holds_imp, ArithFormula.Holds, ArithTerm.eval]
      exact fun a b => hM.q2 _ _
    · refine (holds_close _).2 fun ρ => ?_
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval] using hM.q3
    · refine (holds_close _).2 fun ρ => ?_
      simp only [holds_forall, ArithFormula.Holds, ArithTerm.eval]
      exact fun a b => hM.q4 _ _
    · refine (holds_close _).2 fun ρ => ?_
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval] using hM.q5
    · refine (holds_close _).2 fun ρ => ?_
      simp only [holds_forall, ArithFormula.Holds, ArithTerm.eval]
      exact fun a b => hM.q6 _ _
    · refine (holds_close _).2 fun ρ => ?_
      have hx : x ≠ max x y + 1 := by omega
      have hy : y ≠ max x y + 1 := by omega
      simp only [arithIff, ArithFormula.Holds, holds_imp, ArithTerm.eval, Function.update_self,
        Function.update_of_ne hx, Function.update_of_ne hy]
      exact ⟨(hM.lt _ _).1, (hM.lt _ _).2⟩
    · refine (holds_induction ψ x).2 fun ρ h0 hs => ?_
      -- the variable x becomes the index 0
      have key : ∀ a, ψ.Holds M (Function.update ρ x a) ↔
          SatM M (gcons a ρ) ((un ψ).rename (bnd x)) := fun a => by
        rw [holds_iff, satM_rename]
        have : gcons a ρ ∘ bnd x = Function.update ρ x a := by
          funext y; by_cases h : y = x <;> simp [bnd, h, gcons]
        rw [this]
      simp only [key] at h0 hs ⊢
      exact hM.ind _ ρ h0 hs

#print axioms Bridge2.holds_PA_iff

/-- The derivability relation of the specification is sound: a formula derived from sentences that
hold in a model of PA holds there. -/
theorem derivable_sound {T : Set ArithFormula} (hM : ModelsPA M)
    (hT : ∀ φ ∈ T, ∀ ρ, φ.Holds M ρ) {φ : ArithFormula} (h : ArithDerivable T φ) :
    ∀ ρ, φ.Holds M ρ := by
  induction h with
  | assumption h => exact hT _ h
  | paAxiom h => exact holds_PA_iff.2 hM _ h
  | logicalAxiom h => exact h M
  | modusPonens _ _ ih1 ih2 => exact fun ρ => (holds_imp ρ _ _).1 (ih1 ρ) (ih2 ρ)
  | generalization _ ih => exact fun ρ => (holds_forall ρ _ _).2 fun a => ih _

#print axioms Bridge2.derivable_sound

/-- The theory of a model of PA is a complete, consistent extension of PA in the sense of the
specification. -/
theorem mem_H4_of_model (E : ArithmeticEnumeration) (hM : ModelsPA M) {ω : Behaviour}
    (hω : ∀ n, ω n = true ↔ ∀ ρ, (E.sentence n).Holds M ρ) : ω ∈ _root_.H4 E := by
  have hT : ∀ φ ∈ AssertedTheory E ω, ∀ ρ, φ.Holds M ρ := by
    rintro _ ⟨n, hn, rfl⟩; exact (hω n).1 hn
  have hin : ∀ φ, IsArithSentence φ → (∀ ρ, φ.Holds M ρ) → φ ∈ AssertedTheory E ω := fun φ hs h => by
    obtain ⟨n, rfl⟩ := E.sentence_complete φ hs
    exact ⟨n, (hω n).2 h, rfl⟩
  obtain ⟨a⟩ := M.nonempty
  refine ⟨fun φ h => hin φ (isArithSentence_of_mem_PA h) (holds_PA_iff.2 hM φ h), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, -, rfl⟩; exact E.sentence_is_sentence n
  · intro φ hs
    by_cases h : φ.Holds M (fun _ => a)
    · exact Or.inl (hin φ hs fun ρ => (holds_sentence hs _ _).1 h)
    · exact Or.inr (hin _ hs fun ρ h' => h ((holds_sentence hs _ _).1 h'))
  · exact fun φ hs h => hin φ hs (derivable_sound hM hT h)
  · exact fun h => derivable_sound hM hT h (fun _ => a) rfl

#print axioms Bridge2.mem_H4_of_model

-- Auxiliary lemma for row H4 of Proposition 12.
theorem modelsPA_std : ModelsPA standardArithmetic where
  q1 := Nat.succ_ne_zero
  q2 _ _ := Nat.succ.inj
  q3 := Nat.add_zero
  q4 := Nat.add_succ
  q5 := Nat.mul_zero
  q6 := Nat.mul_succ
  lt := fun (a b : ℕ) => by
    show a < b ↔ ∃ c, a + (c + 1) = b
    exact ⟨fun h => ⟨b - a - 1, by omega⟩, fun ⟨c, h⟩ => by omega⟩
  ind φ ρ h0 hs := fun (a : ℕ) => Nat.rec h0 (fun n ih => hs n ih) a

#print axioms Bridge2.modelsPA_std

end Bridge2
