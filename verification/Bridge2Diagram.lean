import Bridge2Models

/-!
# H4 of the specification as a projection of a Π⁰₁ class

A Henkin diagram is a sequence v that gives a truth value to every formula of the repository (by
code) and satisfies a computable list of finite clauses. `clause` is that list; its last items
connect v with ω. `mem_H4_iff`: ω ∈ H4 exactly when some v satisfies all clauses.
-/

open Describability Describability.Formula Describability.PAEquiv

namespace Bridge2

/-! ## Simultaneous substitution -/

/-- Lifting a substitution under a binder. -/
def up (σ : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | i + 1 => (σ i).rename (· + 1)

/-- Simultaneous substitution in a term. -/
def ssT (σ : ℕ → Term) : Term → Term
  | .zero => .zero
  | .succ t => .succ (ssT σ t)
  | .add a b => .add (ssT σ a) (ssT σ b)
  | .mul a b => .mul (ssT σ a) (ssT σ b)
  | .var i => σ i

/-- Simultaneous substitution in a formula. -/
def ss : (ℕ → Term) → Formula → Formula
  | σ, .eq a b => .eq (ssT σ a) (ssT σ b)
  | σ, .lt a b => .lt (ssT σ a) (ssT σ b)
  | σ, .neg φ => .neg (ss σ φ)
  | σ, .and φ ψ => .and (ss σ φ) (ss σ ψ)
  | σ, .ex φ => .ex (ss (up σ) φ)

-- Auxiliary lemma for the Henkin diagram (Proposition 12, row H4).
theorem sb_rename_succ (t : Term) (k : ℕ) (u : Term) :
    Term.sb t 0 (k + 1) (u.rename (· + 1)) = (Term.sb t 0 k u).rename (· + 1) := by
  induction u with
  | zero => rfl
  | succ u ih => simp [Term.sb, Term.rename, ih]
  | add a b ih1 ih2 => simp [Term.sb, Term.rename, ih1, ih2]
  | mul a b ih1 ih2 => simp [Term.sb, Term.rename, ih1, ih2]
  | var i =>
    simp only [Term.sb, Term.sbVar, Term.rename, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    by_cases h1 : i < k
    · simp [h1, Term.rename]
    · by_cases h2 : i = k
      · subst h2
        simp only [lt_self_iff_false, decide_false, Bool.cond_false, decide_true, Bool.cond_true,
          Term.shiftT, renameT_renameT]
        rfl
      · simp only [h1, h2, decide_false, Bool.cond_false, Term.rename, Term.var.injEq]
        omega

#print axioms Bridge2.sb_rename_succ

-- Auxiliary lemma for the Henkin diagram (Proposition 12, row H4).
theorem sb_ssT (t : Term) (k : ℕ) (σ : ℕ → Term) (u : Term) :
    Term.sb t 0 k (ssT σ u) = ssT (fun i => Term.sb t 0 k (σ i)) u := by
  induction u with
  | var i => rfl
  | _ => simp [ssT, *]

#print axioms Bridge2.sb_ssT

-- Auxiliary lemma for the Henkin diagram (Proposition 12, row H4).
theorem sb_ss (t : Term) (k : ℕ) (σ : ℕ → Term) (φ : Formula) :
    Formula.sb t 0 k (ss σ φ) = ss (fun i => Term.sb t 0 k (σ i)) φ := by
  induction φ generalizing k σ with
  | eq a b => simp [Formula.sb, ss, sb_ssT]
  | lt a b => simp [Formula.sb, ss, sb_ssT]
  | neg φ ih => simp [Formula.sb, ss, ih]
  | and φ ψ ih1 ih2 => simp [Formula.sb, ss, ih1, ih2]
  | ex φ ih =>
    have : (fun i => Term.sb t 0 (k + 1) (up σ i)) = up fun i => Term.sb t 0 k (σ i) := by
      funext i
      cases i with
      | zero => simp [up, Term.sb, Term.sbVar]
      | succ i => exact sb_rename_succ t k (σ i)
    simp [Formula.sb, ss, ih, this]

#print axioms Bridge2.sb_ss

-- Auxiliary lemma for the Henkin diagram (Proposition 12, row H4).
theorem sb_unshift (t u : Term) : Term.sb t 0 0 (u.rename (· + 1)) = u := by
  induction u with
  | var i => rfl
  | zero => rfl
  | _ => simp [Term.rename, *]

#print axioms Bridge2.sb_unshift

/-- Putting t in place of the bound variable of a lifted substitution. -/
theorem subst0_ss (t : Term) (σ : ℕ → Term) (φ : Formula) :
    subst0 t (ss (up σ) φ) = ss (gcons t σ) φ := by
  rw [subst0, sb_ss]
  congr 1
  funext i
  cases i with
  | zero => exact renameT_id t
  | succ i => exact sb_unshift t (σ i)

#print axioms Bridge2.subst0_ss

-- Auxiliary lemma for the Henkin diagram (Proposition 12, row H4).
theorem ssT_var (t : Term) : ssT .var t = t := by induction t <;> simp [ssT, *]

#print axioms Bridge2.ssT_var

-- Auxiliary lemma for the Henkin diagram (Proposition 12, row H4).
theorem ss_var (φ : Formula) : ss .var φ = φ := by
  have : up .var = .var := by funext i; cases i <;> rfl
  induction φ <;> simp [ss, ssT_var, *]

#print axioms Bridge2.ss_var

/-! ## Diagrams and the term model -/

/-- The conditions on a truth assignment V of the formulas: the connectives, witnesses for ∃,
equality, and the axioms of PA. The witness of ∃φ is the variable whose index is the code of ∃φ. -/
structure Diagram (V : Formula → Prop) : Prop where
  neg : ∀ φ, V (.neg φ) ↔ ¬ V φ
  and : ∀ φ ψ, V (.and φ ψ) ↔ V φ ∧ V ψ
  ex : ∀ t φ, V (subst0 t φ) → V (.ex φ)
  wit : ∀ φ, V (.ex φ) → V (subst0 (.var (enc (.ex φ))) φ)
  refl : ∀ t, V (.eq t t)
  leib : ∀ s t φ, V (.eq s t) → V (subst0 s φ) → V (subst0 t φ)
  ax : ∀ φ ∈ hAx, V φ
  ind : ∀ φ, V (indAx φ)

namespace Diagram

variable {V : Formula → Prop} (D : Diagram V)
include D

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem symm {s t : Term} (h : V (.eq s t)) : V (.eq t s) := by
  have := D.leib s t (.eq (.var 0) (s.rename (· + 1))) h
  simp only [subst0, Formula.sb, sb_unshift, Term.sb, Term.sbVar] at this
  simpa [Term.shiftT, renameT_id, show (fun i : ℕ => i) = id from rfl] using
    this (by simpa [Term.shiftT, renameT_id, show (fun i : ℕ => i) = id from rfl] using D.refl s)

#print axioms Bridge2.Diagram.symm

/-- Leibniz's rule for one-hole contexts of terms: C is given with the hole as variable 0. -/
theorem congrT (C : Term) {s t : Term} (h : V (.eq s t)) :
    V (.eq (Term.sb s 0 0 C) (Term.sb t 0 0 C)) := by
  have := D.leib s t (.eq ((Term.sb s 0 0 C).rename (· + 1)) C) h
  simp only [subst0, Formula.sb, sb_unshift] at this
  exact this (D.refl _)

#print axioms Bridge2.Diagram.congrT

-- Auxiliary lemma for the term model (Proposition 12, row H4).
omit D in
theorem sb_var0 (s : Term) : Term.sb s 0 0 (.var 0) = s :=
  renameT_id s

#print axioms Bridge2.Diagram.sb_var0

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem trans {s t u : Term} (h1 : V (.eq s t)) (h2 : V (.eq t u)) : V (.eq s u) := by
  have := D.leib t u (.eq (s.rename (· + 1)) (.var 0)) h2
  simp only [subst0, Formula.sb, sb_unshift, sb_var0] at this
  exact this h1

#print axioms Bridge2.Diagram.trans

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem succ {s t : Term} (h : V (.eq s t)) : V (.eq (.succ s) (.succ t)) := by
  have := D.congrT (.succ (.var 0)) h
  simpa only [show ∀ s u : Term, Term.sb s 0 0 (.succ u) = .succ (Term.sb s 0 0 u) from
    fun _ _ => rfl, sb_var0] using this

#print axioms Bridge2.Diagram.succ

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem add {s t s' t' : Term} (h : V (.eq s t)) (h' : V (.eq s' t')) :
    V (.eq (.add s s') (.add t t')) := by
  have h1 := D.congrT (.add (.var 0) (s'.rename (· + 1))) h
  have h2 := D.congrT (.add (t.rename (· + 1)) (.var 0)) h'
  simp only [show ∀ s u u' : Term, Term.sb s 0 0 (.add u u') = .add (Term.sb s 0 0 u)
    (Term.sb s 0 0 u') from fun _ _ _ => rfl, sb_var0, sb_unshift] at h1 h2
  exact D.trans h1 h2

#print axioms Bridge2.Diagram.add

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem mul {s t s' t' : Term} (h : V (.eq s t)) (h' : V (.eq s' t')) :
    V (.eq (.mul s s') (.mul t t')) := by
  have h1 := D.congrT (.mul (.var 0) (s'.rename (· + 1))) h
  have h2 := D.congrT (.mul (t.rename (· + 1)) (.var 0)) h'
  simp only [show ∀ s u u' : Term, Term.sb s 0 0 (.mul u u') = .mul (Term.sb s 0 0 u)
    (Term.sb s 0 0 u') from fun _ _ _ => rfl, sb_var0, sb_unshift] at h1 h2
  exact D.trans h1 h2

#print axioms Bridge2.Diagram.mul

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem lt {s t s' t' : Term} (h : V (.eq s t)) (h' : V (.eq s' t')) (h0 : V (.lt s s')) :
    V (.lt t t') := by
  have h1 := D.leib s t (.lt (.var 0) (s'.rename (· + 1))) h
  have h2 := D.leib s' t' (.lt (t.rename (· + 1)) (.var 0)) h'
  simp only [subst0, Formula.sb, sb_var0, sb_unshift] at h1 h2
  exact h2 (h1 h0)

#print axioms Bridge2.Diagram.lt

/-- Provable equality of terms. -/
def setoid : Setoid Term where
  r s t := V (.eq s t)
  iseqv := ⟨D.refl, D.symm, D.trans⟩

/-- The term model. -/
def model : ArithStructure where
  Carrier := Quotient D.setoid
  nonempty := ⟨Quotient.mk _ .zero⟩
  zero := Quotient.mk _ .zero
  succ := Quotient.map Term.succ fun _ _ h => D.succ h
  add := Quotient.map₂ Term.add fun _ _ h _ _ h' => D.add h h'
  mul := Quotient.map₂ Term.mul fun _ _ h _ _ h' => D.mul h h'
  lt := Quotient.lift₂ (fun s t => V (.lt s t)) fun _ _ _ _ h h' =>
    propext ⟨D.lt h h', D.lt (D.symm h) (D.symm h')⟩

/-- The class of a term. -/
def cls (t : Term) : D.model.Carrier := Quotient.mk D.setoid t

-- Auxiliary lemma for the term model (Proposition 12, row H4).
theorem evM_model (σ : ℕ → Term) (t : Term) :
    evM D.model (fun i => D.cls (σ i)) t = D.cls (ssT σ t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evM, ih]; rfl
  | add a b ih1 ih2 => simp only [evM, ih1, ih2]; rfl
  | mul a b ih1 ih2 => simp only [evM, ih1, ih2]; rfl
  | var i => rfl

#print axioms Bridge2.Diagram.evM_model

/-- The truth lemma of the term model. -/
theorem satM_model (φ : Formula) : ∀ σ : ℕ → Term,
    SatM D.model (fun i => D.cls (σ i)) φ ↔ V (ss σ φ) := by
  induction φ with
  | eq a b =>
    intro σ
    simp only [SatM, evM_model, ss]
    exact Quotient.eq (r := D.setoid)
  | lt a b => intro σ; simp only [SatM, evM_model, ss]; exact Iff.rfl
  | neg φ ih => intro σ; simp only [SatM, ih, ss, D.neg]
  | and φ ψ ih1 ih2 => intro σ; simp only [SatM, ih1, ih2, ss, D.and]
  | ex φ ih =>
    intro σ
    have hc : ∀ t, gcons (D.cls t) (fun i => D.cls (σ i)) = fun i => D.cls (gcons t σ i) :=
      fun t => by funext i; cases i <;> rfl
    simp only [SatM, ss]
    constructor
    · rintro ⟨a, ha⟩
      induction a using Quotient.inductionOn with
      | _ t =>
        change SatM D.model (gcons (D.cls t) _) φ at ha
        rw [hc, ih, ← subst0_ss] at ha
        exact D.ex t _ ha
    · intro h
      refine ⟨D.cls (.var (enc (.ex (ss (up σ) φ)))), ?_⟩
      rw [hc, ih, ← subst0_ss]
      exact D.wit _ h

#print axioms Bridge2.Diagram.satM_model

/-- In the valuation that sends every variable to its own class, truth is V. -/
theorem satM_id (φ : Formula) : SatM D.model (fun i => D.cls (.var i)) φ ↔ V φ := by
  rw [D.satM_model, ss_var]

#print axioms Bridge2.Diagram.satM_id

/-- The term model is a model of PA. -/
theorem modelsPA : ModelsPA D.model := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (satM_hAx (M := D.model) fun i => D.cls (.var i)).1
    fun φ h => (D.satM_id φ).2 (D.ax φ h)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun φ ρ h0 hs => ?_⟩
  -- the parameters are classes of terms; they are substituted into the formula
  obtain ⟨σ, rfl⟩ : ∃ σ : ℕ → Term, (fun i => D.cls (σ i)) = ρ :=
    ⟨fun i => (ρ i).out, funext fun i => Quotient.out_eq _⟩
  have key : ∀ a, SatM D.model (gcons a fun i => D.cls (.var i)) (ss (up σ) φ) ↔
      SatM D.model (gcons a fun i => D.cls (σ i)) φ := by
    intro a
    induction a using Quotient.inductionOn with
    | _ t =>
      have hc : ∀ τ : ℕ → Term, gcons (D.cls t) (fun i => D.cls (τ i)) =
          fun i => D.cls (gcons t τ i) := fun τ => by funext i; cases i <;> rfl
      change SatM D.model (gcons (D.cls t) _) _ ↔ SatM D.model (gcons (D.cls t) _) _
      rw [hc, hc, D.satM_model, D.satM_model, ← subst0_ss, ← subst0_ss]
      have : up .var = .var := by funext i; cases i <;> rfl
      rw [this, ss_var]
  have hi := (satM_indAx _ _).1 ((D.satM_id _).2 (D.ind (ss (up σ) φ)))
  simp only [key] at hi
  exact hi h0 hs

#print axioms Bridge2.Diagram.modelsPA

end Diagram

/-! ## Henkin valuations -/

-- Auxiliary lemma for the Henkin valuation (Proposition 12, row H4).
theorem occT_lt_enc {i : ℕ} (t : Term) (h : OccT i t) : i < t.enc := by
  induction t with
  | zero => exact h.elim
  | succ t ih => have := ih h; simp only [Term.enc]; omega
  | add a b ih1 ih2 =>
    have := Nat.left_le_pair a.enc b.enc
    have := Nat.right_le_pair a.enc b.enc
    simp only [Term.enc]
    rcases h with h | h
    · have := ih1 h; omega
    · have := ih2 h; omega
  | mul a b ih1 ih2 =>
    have := Nat.left_le_pair a.enc b.enc
    have := Nat.right_le_pair a.enc b.enc
    simp only [Term.enc]
    rcases h with h | h
    · have := ih1 h; omega
    · have := ih2 h; omega
  | var j => have : j = i := h; simp only [Term.enc]; omega

#print axioms Bridge2.occT_lt_enc

-- Auxiliary lemma for the Henkin valuation (Proposition 12, row H4).
theorem occ_lt_enc {i : ℕ} (φ : Formula) (h : Occ i φ) : i < enc φ := by
  induction φ generalizing i with
  | eq a b =>
    have := Nat.left_le_pair a.enc b.enc
    have := Nat.right_le_pair a.enc b.enc
    simp only [enc]
    rcases h with h | h <;> have := occT_lt_enc _ h <;> omega
  | lt a b =>
    have := Nat.left_le_pair a.enc b.enc
    have := Nat.right_le_pair a.enc b.enc
    simp only [enc]
    rcases h with h | h <;> have := occT_lt_enc _ h <;> omega
  | neg φ ih => have := ih h; simp only [enc]; omega
  | and φ ψ ih1 ih2 =>
    have := Nat.left_le_pair (enc φ) (enc ψ)
    have := Nat.right_le_pair (enc φ) (enc ψ)
    simp only [enc]
    rcases h with h | h
    · have := ih1 h; omega
    · have := ih2 h; omega
  | ex φ ih => have := ih h; simp only [enc]; omega

#print axioms Bridge2.occ_lt_enc

/-- A Henkin valuation: the variable whose index is the code of ∃φ is a witness of ∃φ. -/
def Henkin (M : ArithStructure) (ρ : ℕ → M.Carrier) : Prop :=
  ∀ φ, SatM M ρ (.ex φ) → SatM M (gcons (ρ (enc (.ex φ))) ρ) φ

/-- Every structure has a Henkin valuation. -/
theorem exists_henkin (M : ArithStructure) : ∃ ρ : ℕ → M.Carrier, Henkin M ρ := by
  classical
  obtain ⟨d⟩ := M.nonempty
  let step : (n : ℕ) → ((m : ℕ) → m < n → M.Carrier) → M.Carrier := fun n prev =>
    if h : ∃ a, SatM M (gcons a fun m => if hm : m < n then prev m hm else d) (c1 (dec n)) then
      Classical.choose h else d
  let ρ : ℕ → M.Carrier := fun n => Nat.strongRec (motive := fun _ => M.Carrier) step n
  have hρ : ∀ n, ρ n = step n fun m _ => ρ m := fun n => by
    show Nat.strongRec (motive := fun _ => M.Carrier) step n = _
    rw [Nat.strongRec_eq]
  refine ⟨ρ, fun φ h => ?_⟩
  set n := enc (.ex φ) with hn
  have hc : c1 (dec n) = φ := by rw [hn, dec_enc, c1_ex]
  -- below n the restricted valuation agrees with ρ, and only those indices occur
  have hag : ∀ a, SatM M (gcons a fun m => if _ : m < n then ρ m else d) φ ↔
      SatM M (gcons a ρ) φ := fun a => satM_congr φ fun i hi => by
    cases i with
    | zero => rfl
    | succ i =>
      have : i < n := occ_lt_enc (.ex φ) hi
      simp [gcons, this]
  obtain ⟨a, ha⟩ := h
  have hex : ∃ a, SatM M (gcons a fun m => if _ : m < n then ρ m else d) (c1 (dec n)) :=
    ⟨a, by rw [hc]; exact (hag a).2 ha⟩
  have h1 : ρ n = Classical.choose hex := by
    rw [hρ]; exact dite_eq_left hex
  have h2 := Classical.choose_spec hex
  rw [← h1, hc] at h2
  exact (hag _).1 h2

#print axioms Bridge2.exists_henkin

/-! ## The clauses -/

/-- A literal: a position of the joined sequence and the required bit. Position 2k is v(k), position
2k + 1 is ω(k). -/
abbrev Lit := ℕ × Bool

/-- The joined sequence. -/
def join (v ω : ℕ → Bool) (p : ℕ) : Bool := bif decide (p % 2 = 0) then v (p / 2) else ω (p / 2)

/-- The literal “v gives φ the value b”. -/
def lv (φ : Formula) (b : Bool) : Lit := (2 * enc φ, b)

/-- The clauses. r is the kind, a, b, c are parameters; m is the code of the translation of the
sentence number a. -/
def clauseG (r a b c m : ℕ) : List Lit :=
  [ [lv (.neg (dec a)) true, lv (dec a) true],
    [lv (.neg (dec a)) false, lv (dec a) false],
    [lv (.and (dec a) (dec b)) false, lv (dec a) true],
    [lv (.and (dec a) (dec b)) false, lv (dec b) true],
    [lv (.and (dec a) (dec b)) true, lv (dec a) false, lv (dec b) false],
    [lv (subst0 (Term.dec b) (dec a)) false, lv (.ex (dec a)) true],
    [lv (.ex (dec a)) false, lv (subst0 (.var (enc (.ex (dec a)))) (dec a)) true],
    [lv (.eq (Term.dec b) (Term.dec b)) true],
    [lv (.eq (Term.dec b) (Term.dec c)) false, lv (subst0 (Term.dec b) (dec a)) false,
      lv (subst0 (Term.dec c) (dec a)) true],
    [lv (hAx.getD a ltDef) true],
    [lv (indAx (dec a)) true],
    [(2 * m, false), (2 * a + 1, true)] ].getD r [(2 * m, true), (2 * a + 1, false)]

/-- The clause number j; θ(n) is the code of the translation of the n-th sentence. -/
def clause (θ : ℕ → ℕ) (j : ℕ) : List Lit :=
  clauseG j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.1 j.unpair.2.unpair.2.unpair.2
    (θ j.unpair.2.unpair.1)

/-- The joined sequence satisfies the clause. -/
def SatC (v ω : ℕ → Bool) (L : List Lit) : Prop := ∃ l ∈ L, join v ω l.1 = l.2

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem join_even (v ω : ℕ → Bool) (k : ℕ) : join v ω (2 * k) = v k := by simp [join]

#print axioms Bridge2.join_even

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem join_odd (v ω : ℕ → Bool) (k : ℕ) : join v ω (2 * k + 1) = ω k := by
  simp [join, Nat.add_mod]; congr 1; omega

#print axioms Bridge2.join_odd

/-- If all clauses hold, v is a diagram, and ω(n) is the value of the n-th sentence. -/
theorem diagram_of_clauses {θ : ℕ → ℕ} {v ω : ℕ → Bool} (h : ∀ j, SatC v ω (clause θ j)) :
    Diagram (fun φ => v (enc φ) = true) ∧ ∀ n, ω n = v (θ n) := by
  have hc : ∀ r a b c, SatC v ω (clauseG r a b c (θ a)) := fun r a b c => by
    simpa [clause] using h (Nat.pair r (Nat.pair a (Nat.pair b c)))
  have lv' : ∀ φ b, join v ω (lv φ b).1 = v (enc φ) := fun φ b => join_even v ω _
  have lv2 : ∀ φ b, (lv φ b).2 = b := fun φ b => rfl
  simp only [SatC] at hc
  refine ⟨⟨fun φ => ?_, fun φ ψ => ?_, fun t φ => ?_, fun φ => ?_, fun t => ?_, fun s t φ => ?_,
    fun φ hφ => ?_, fun φ => ?_⟩, fun n => ?_⟩
  · have h1 := hc 0 (enc φ) 0 0
    have h2 := hc 1 (enc φ) 0 0
    simp [clauseG, lv', lv2, dec_enc] at h1 h2
    cases h3 : v (enc φ) <;> simp_all
  · have h1 := hc 2 (enc φ) (enc ψ) 0
    have h2 := hc 3 (enc φ) (enc ψ) 0
    have h3 := hc 4 (enc φ) (enc ψ) 0
    simp [clauseG, lv', lv2, dec_enc] at h1 h2 h3
    cases h4 : v (enc φ) <;> cases h5 : v (enc ψ) <;> simp_all
  · have h1 := hc 5 (enc φ) t.enc 0
    simp [clauseG, lv', lv2, dec_enc, Term.dec_enc] at h1
    intro h2; simpa [h2] using h1
  · have h1 := hc 6 (enc φ) 0 0
    simp [clauseG, lv', lv2, dec_enc] at h1
    intro h2; simpa [h2] using h1
  · have h1 := hc 7 0 t.enc 0
    simpa [clauseG, lv', lv2, Term.dec_enc] using h1
  · have h1 := hc 8 (enc φ) s.enc t.enc
    simp [clauseG, lv', lv2, dec_enc, Term.dec_enc] at h1
    intro h2 h3; simpa [h2, h3] using h1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hφ
    have h1 := hc 9 i 0 0
    simp only [clauseG, List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton,
      exists_eq_left, lv', lv2] at h1
    rwa [List.getD_eq_getElem _ _ hi] at h1
  · have h1 := hc 10 (enc φ) 0 0
    simpa [clauseG, lv', lv2, dec_enc] using h1
  · have h1 := hc 11 n 0 0
    have h2 := hc 12 n 0 0
    simp [clauseG, join_even, join_odd] at h1 h2
    cases h3 : v (θ n) <;> cases h4 : ω n <;> simp_all

#print axioms Bridge2.diagram_of_clauses

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem satC_cons {v ω : ℕ → Bool} {l : Lit} {L : List Lit} :
    SatC v ω (l :: L) ↔ join v ω l.1 = l.2 ∨ SatC v ω L := by simp [SatC]

#print axioms Bridge2.satC_cons

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem satC_nil {v ω : ℕ → Bool} : ¬ SatC v ω [] := by simp [SatC]

#print axioms Bridge2.satC_nil

/-! ## A theory in H4 satisfies the clauses -/

section theory

variable (E : ArithmeticEnumeration)

/-- The code of the translation of the n-th sentence. -/
def θ (n : ℕ) : ℕ := enc (un (E.sentence n))

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem computable_θ : Computable (θ E) := by
  obtain ⟨x, hx, hraw⟩ := exists_raw E.sentenceCode_computable E.sentenceCode_correct
  exact ((primrec_enc.comp primrec_unR).to_comp.comp hx).of_eq fun n => by simp [θ, unR, hraw]

#print axioms Bridge2.computable_θ

open Classical in
/-- The truth values in a valuation, by code. -/
noncomputable def valD (M : ArithStructure) (ρ : ℕ → M.Carrier) (n : ℕ) : Bool :=
  decide (SatM M ρ (dec n))

variable {E}

/-- Every clause follows from one sentence of the theory: in a structure where this sentence holds,
the truth values in any Henkin valuation satisfy the clause. -/
theorem exists_sentence_for {ω : Behaviour} (hω : ω ∈ _root_.H4 E) (j : ℕ) :
    ∃ s ∈ AssertedTheory E ω, ∀ (M : ArithStructure), (∀ ρ, s.Holds M ρ) →
      ∀ ρ, Henkin M ρ → SatC (valD M ρ) ω (clause (θ E) j) := by
  classical
  obtain ⟨hPA, hsent, hcompl, -, -⟩ := hω
  have hlvT : ∀ (M : ArithStructure) (ρ : ℕ → M.Carrier) φ,
      (join (valD M ρ) ω (lv φ true).1 = (lv φ true).2) ↔ SatM M ρ φ := by
    intro M ρ φ
    simp only [lv, join_even, valD, dec_enc, decide_eq_true_eq]
  have hlvF : ∀ (M : ArithStructure) (ρ : ℕ → M.Carrier) φ,
      (join (valD M ρ) ω (lv φ false).1 = (lv φ false).2) ↔ ¬ SatM M ρ φ := by
    intro M ρ φ
    simp only [lv, join_even, valD, dec_enc, decide_eq_false_iff_not]
  -- some element of the theory, for the clauses that hold in every structure
  have hany : ∃ s, s ∈ AssertedTheory E ω := ⟨_, hPA (Or.inl ⟨0, rfl⟩)⟩
  obtain ⟨s0, hs0⟩ := hany
  -- the named axioms are true in the structure exactly when the repository's are
  have hq : ∀ φ ∈ hAx, ∃ s ∈ PA, ∀ (M : ArithStructure), (∀ ρ, s.Holds M ρ) → ∀ ρ, SatM M ρ φ := by
    intro φ hφ
    simp only [hAx, baseAx, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, Or.inl ⟨0, rfl⟩, fun M h ρ => ?_⟩
      have h1 := (holds_close _).1 h ρ
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval, satM_all, SatM, evM, gcons] using h1
    · refine ⟨_, Or.inr (Or.inl ⟨0, 1, rfl⟩), fun M h ρ => ?_⟩
      have h1 := (holds_close _).1 h ρ
      simpa [holds_forall, holds_imp, ArithFormula.Holds, ArithTerm.eval, satM_all, satM_imp, SatM,
        evM, gcons] using h1
    · refine ⟨_, Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)), fun M h ρ => ?_⟩
      have h1 := (holds_close _).1 h ρ
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval, satM_all, SatM, evM, gcons] using h1
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩))), fun M h ρ => ?_⟩
      have h1 := (holds_close _).1 h ρ
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval, satM_all, SatM, evM, gcons] using h1
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))), fun M h ρ => ?_⟩
      have h1 := (holds_close _).1 h ρ
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval, satM_all, SatM, evM, gcons] using h1
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩))))), fun M h ρ => ?_⟩
      have h1 := (holds_close _).1 h ρ
      simpa [holds_forall, ArithFormula.Holds, ArithTerm.eval, satM_all, SatM, evM, gcons] using h1
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩)))))),
        fun M h ρ => ?_⟩
      have h1 := fun a b : M.Carrier => (holds_close _).1 h
        (Function.update (Function.update ρ 0 a) 1 b)
      simp only [ltDef, PAEquiv.iff, satM_all, satM_imp, SatM, evM, gcons]
      simpa [holds_imp, arithIff, ArithFormula.Holds, ArithTerm.eval] using h1
  have hind : ∀ φ, ∃ s ∈ PA, ∀ (M : ArithStructure), (∀ ρ, s.Holds M ρ) →
      ∀ ρ, SatM M ρ (indAx φ) := by
    intro φ
    obtain ⟨ψ, hψ⟩ := un_surj φ
    refine ⟨arithInductionAxiom ψ 0,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ, 0, rfl⟩)))))), fun M h ρ => ?_⟩
    have hi := (holds_induction ψ 0).1 h (gcons M.zero ρ)
    have hu : ∀ a : M.Carrier, Function.update (gcons M.zero ρ) 0 a = gcons a ρ := fun a => by
      funext i; cases i <;> simp [gcons]
    simp only [hu, holds_iff, hψ] at hi
    exact (satM_indAx ρ φ).2 hi
  simp only [clause]
  set r := j.unpair.1
  set a := j.unpair.2.unpair.1
  set b := j.unpair.2.unpair.2.unpair.1
  set c := j.unpair.2.unpair.2.unpair.2
  clear_value r a b c
  have hω' : ∀ n, ω n = true → E.sentence n ∈ AssertedTheory E ω := fun n h => ⟨n, h, rfl⟩
  have hω'' : ∀ n, ω n = false → ArithFormula.neg (E.sentence n) ∈ AssertedTheory E ω := by
    intro n h
    rcases hcompl _ (E.sentence_is_sentence n) with ⟨m, hm, he⟩ | h1
    · have := E.sentence_injective he
      subst this; rw [hm] at h; cases h
    · exact h1
  have hθ : ∀ (M : ArithStructure) (ρ : ℕ → M.Carrier),
      valD M ρ (θ E a) = decide ((E.sentence a).Holds M ρ) := fun M ρ => by
    simp only [valD, θ, dec_enc, holds_iff]
  by_cases h9 : r = 9
  · subst h9
    obtain ⟨s, hs, h⟩ := hq (hAx.getD a ltDef) (by
      by_cases ha : a < hAx.length
      · rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
      · rw [List.getD_eq_default _ _ (by omega)]; simp [hAx])
    refine ⟨s, hPA hs, fun M hM ρ _ => ?_⟩
    simp only [clauseG, List.getD_cons_succ, List.getD_cons_zero, satC_cons, hlvT]
    exact Or.inl (h M hM ρ)
  by_cases h10 : r = 10
  · subst h10
    obtain ⟨s, hs, h⟩ := hind (dec a)
    refine ⟨s, hPA hs, fun M hM ρ _ => ?_⟩
    simp only [clauseG, List.getD_cons_succ, List.getD_cons_zero, satC_cons, hlvT]
    exact Or.inl (h M hM ρ)
  by_cases h11 : 11 ≤ r
  · -- the value of the sentence number a
    have hval : ∃ s ∈ AssertedTheory E ω, ∀ (M : ArithStructure), (∀ ρ, s.Holds M ρ) →
        ∀ ρ, valD M ρ (θ E a) = ω a := by
      cases h : ω a with
      | true => exact ⟨_, hω' a h, fun M hM ρ => by rw [hθ]; exact decide_eq_true (hM ρ)⟩
      | false => exact ⟨_, hω'' a h, fun M hM ρ => by rw [hθ]; exact decide_eq_false (hM ρ)⟩
    obtain ⟨s, hs, h⟩ := hval
    refine ⟨s, hs, fun M hM ρ _ => ?_⟩
    have h1 := h M hM ρ
    obtain rfl | hr : r = 11 ∨ 12 ≤ r := by omega
    · simp only [clauseG, List.getD_cons_succ, List.getD_cons_zero, satC_cons, join_even, join_odd, h1]
      cases ω a <;> simp
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 12 := ⟨r - 12, by omega⟩
      simp only [clauseG, List.getD_cons_succ, List.getD_nil, satC_cons, join_even, join_odd, h1]
      cases ω a <;> simp
  refine ⟨s0, hs0, fun M _ ρ hρ => ?_⟩
  have h8 : r < 9 := by omega
  interval_cases r <;>
    simp only [clauseG, List.getD_cons_succ, List.getD_cons_zero, satC_cons, satC_nil, hlvT, hlvF, SatM,
      or_false, satM_subst0]
  · tauto
  · tauto
  · tauto
  · tauto
  · tauto
  · rw [← imp_iff_not_or]; exact fun h => ⟨_, h⟩
  · rw [← imp_iff_not_or]; exact fun h => hρ _ h
  · rw [← imp_iff_not_or, ← imp_iff_not_or]; intro h; rw [h]; exact id

#print axioms Bridge2.exists_sentence_for

/-- Finitely many elements of a consistent theory of sentences have a common model. -/
theorem exists_model {T : Set ArithFormula} (hT : ∀ φ ∈ T, IsArithSentence φ)
    (hc : SyntacticallyConsistent T) (S : List ArithFormula) (hS : ∀ s ∈ S, s ∈ T) :
    ∃ M : ArithStructure, ∀ s ∈ S, ∀ ρ, s.Holds M ρ := by
  by_contra hno
  push Not at hno
  apply hc
  -- otherwise S₁ → (S₂ → … → ¬(0 = 0)) is valid
  have hval : ArithLogicalValidity (S.foldr arithImp (.neg (.eq .zero .zero))) := by
    intro M ρ
    obtain ⟨s, hs, ρ', h⟩ := hno M
    have hf : ¬ s.Holds M ρ := fun h1 => h ((holds_sentence (hT s (hS s hs)) _ _).1 h1)
    clear hno hS h
    induction S with
    | nil => simp at hs
    | cons t S ih =>
      rw [List.foldr_cons, holds_imp]
      intro ht
      rcases List.mem_cons.1 hs with rfl | hs
      · exact absurd ht hf
      · exact ih hs
  have h := ArithDerivable.logicalAxiom (T := T) hval
  clear hval hno
  induction S with
  | nil => exact h
  | cons t S ih =>
    exact ih (fun s hs => hS s (List.mem_cons_of_mem _ hs))
      (.modusPonens h (.assumption (hS t (by simp))))

#print axioms Bridge2.exists_model

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem continuous_join (ω : ℕ → Bool) (p : ℕ) : Continuous fun v : ℕ → Bool => join v ω p := by
  simp only [join]
  cases decide (p % 2 = 0) with
  | true => exact continuous_apply _
  | false => exact continuous_const

#print axioms Bridge2.continuous_join

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem isClosed_satC (ω : ℕ → Bool) (L : List Lit) : IsClosed {v | SatC v ω L} := by
  induction L with
  | nil => simp [satC_nil]
  | cons l L ih =>
    simp only [satC_cons, Set.ofPred_or]
    exact (isClosed_eq (continuous_join ω l.1) continuous_const).union ih

#print axioms Bridge2.isClosed_satC

/-- H4 is a projection of a Π⁰₁ class: ω ∈ H4 exactly when some v satisfies all clauses. -/
theorem mem_H4_iff (ω : Behaviour) :
    ω ∈ _root_.H4 E ↔ ∃ v, ∀ j, SatC v ω (clause (θ E) j) := by
  constructor
  · intro hω
    choose s hs h using exists_sentence_for hω
    have hfin : ∀ N, ∃ v, ∀ j < N, SatC v ω (clause (θ E) j) := fun N => by
      obtain ⟨M, hM⟩ := exists_model hω.2.1 hω.2.2.2.2 ((List.range N).map s) (by
        intro t ht; obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht; exact hs j)
      obtain ⟨ρ, hρ⟩ := exists_henkin M
      exact ⟨valD M ρ, fun j hj => h j M
        (hM _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)) ρ hρ⟩
    have hcl : ∀ N, IsClosed {v : ℕ → Bool | ∀ j < N, SatC v ω (clause (θ E) j)} := fun N => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_satC ω _
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun N => {v : ℕ → Bool | ∀ j < N, SatC v ω (clause (θ E) j)})
      (fun N v hv j hj => hv j (Nat.lt_succ_of_lt hj)) hfin (hcl 0).isCompact hcl
    exact ⟨v, fun j => Set.mem_iInter.1 hv (j + 1) j (Nat.lt_succ_self j)⟩
  · rintro ⟨v, hv⟩
    obtain ⟨D, hω⟩ := diagram_of_clauses hv
    refine mem_H4_of_model E D.modelsPA fun n => ?_
    rw [hω]
    have h1 := (D.satM_id (un (E.sentence n))).symm
    rw [← holds_iff] at h1
    refine h1.trans ⟨fun h ρ => (holds_sentence (E.sentence_is_sentence n) _ _).1 h, fun h => h _⟩

#print axioms Bridge2.mem_H4_iff

/-- Every element of H4 is the theory of a model of PA. -/
theorem exists_model_of_mem_H4 {ω : Behaviour} (h : ω ∈ _root_.H4 E) :
    ∃ M, ModelsPA M ∧ ∀ n, ω n = true ↔ ∀ ρ, (E.sentence n).Holds M ρ := by
  obtain ⟨v, hv⟩ := (mem_H4_iff ω).1 h
  obtain ⟨D, hω⟩ := diagram_of_clauses hv
  refine ⟨D.model, D.modelsPA, fun n => ?_⟩
  rw [hω]
  have h1 := (D.satM_id (un (E.sentence n))).symm
  rw [← holds_iff] at h1
  exact h1.trans ⟨fun h ρ => (holds_sentence (E.sentence_is_sentence n) _ _).1 h, fun h => h _⟩

#print axioms Bridge2.exists_model_of_mem_H4

/-! ## Refutability with certainty -/

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem primrec_clauseG : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
    clauseG p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hr : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have ha : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hm : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA := primrec_dec.comp ha
  have hB := primrec_dec.comp hb
  have hs := Term.primrec_dec.comp hb
  have ht := Term.primrec_dec.comp hc
  have hor : Primrec₂ Formula.or :=
    primrec_neg.comp (primrec_and.comp (primrec_neg.comp Primrec.fst) (primrec_neg.comp Primrec.snd))
  have himp : Primrec₂ imp := hor.comp (primrec_neg.comp Primrec.fst) Primrec.snd
  have hall : Primrec all := primrec_neg.comp (primrec_ex.comp primrec_neg)
  have hind : Primrec indAx := himp.comp
    (primrec_and.comp (primrec_subst0.comp (Primrec.const _) Primrec.id)
      (hall.comp (himp.comp Primrec.id primrec_substS))) hall
  have hlv : ∀ {f : ℕ × ℕ × ℕ × ℕ × ℕ → Formula} (b : Bool), Primrec f →
      Primrec fun p => lv (f p) b := fun b hf =>
    Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (primrec_enc.comp hf)) (Primrec.const b)
  have l1 : ∀ {f : ℕ × ℕ × ℕ × ℕ × ℕ → Lit}, Primrec f → Primrec fun p => [f p] := fun h =>
    Primrec.list_cons.comp h (Primrec.const [])
  have l2 : ∀ {f g : ℕ × ℕ × ℕ × ℕ × ℕ → Lit}, Primrec f → Primrec g →
      Primrec fun p => [f p, g p] := fun h h' => Primrec.list_cons.comp h (l1 h')
  have l3 : ∀ {f g k : ℕ × ℕ × ℕ × ℕ × ℕ → Lit}, Primrec f → Primrec g → Primrec k →
      Primrec fun p => [f p, g p, k p] := fun h h' h'' => Primrec.list_cons.comp h (l2 h' h'')
  have hand := primrec_and.comp hA hB
  have hex := primrec_ex.comp hA
  have hsub := primrec_subst0.comp hs hA
  have hm0 : ∀ b : Bool, Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => ((2 * p.2.2.2.2, b) : Lit) := fun b =>
    Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const b)
  have ha0 : ∀ b : Bool, Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => ((2 * p.2.1 + 1, b) : Lit) := fun b =>
    Primrec.pair (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) ha)) (Primrec.const b)
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (Primrec.list_cons.comp (l2 (hlv true (primrec_neg.comp hA)) (hlv true hA)) <|
     Primrec.list_cons.comp (l2 (hlv false (primrec_neg.comp hA)) (hlv false hA)) <|
     Primrec.list_cons.comp (l2 (hlv false hand) (hlv true hA)) <|
     Primrec.list_cons.comp (l2 (hlv false hand) (hlv true hB)) <|
     Primrec.list_cons.comp (l3 (hlv true hand) (hlv false hA) (hlv false hB)) <|
     Primrec.list_cons.comp (l2 (hlv false hsub) (hlv true hex)) <|
     Primrec.list_cons.comp (l2 (hlv false hex) (hlv true (primrec_subst0.comp
      (Term.primrec_var.comp (primrec_enc.comp hex)) hA))) <|
     Primrec.list_cons.comp (l1 (hlv true (primrec_eq.comp hs hs))) <|
     Primrec.list_cons.comp (l3 (hlv false (primrec_eq.comp hs ht)) (hlv false hsub)
      (hlv true (primrec_subst0.comp ht hA))) <|
     Primrec.list_cons.comp (l1 (hlv true ((Primrec.list_getD ltDef).comp (Primrec.const hAx) ha))) <|
     Primrec.list_cons.comp (l1 (hlv true (hind.comp hA))) <|
     Primrec.list_cons.comp (l2 (hm0 false) (ha0 true)) (Primrec.const [])) hr)
    (l2 (hm0 true) (ha0 false))

#print axioms Bridge2.primrec_clauseG

variable (E)

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem computable_clause : Computable (clause (θ E)) := by
  have h1 : Primrec fun j : ℕ => j.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun j : ℕ => j.unpair.2 := Primrec.snd.comp Primrec.unpair
  have ha := h1.comp h2
  have hbc := h2.comp h2
  have hp : Computable fun j : ℕ => (j.unpair.1, j.unpair.2.unpair.1, j.unpair.2.unpair.2.unpair.1,
      j.unpair.2.unpair.2.unpair.2, θ E j.unpair.2.unpair.1) :=
    Computable.pair h1.to_comp (Computable.pair ha.to_comp
      (Computable.pair (h1.comp hbc).to_comp (Computable.pair (h2.comp hbc).to_comp
        ((computable_θ E).comp ha.to_comp))))
  exact (primrec_clauseG.to_comp.comp hp).of_eq fun j => by simp only [clause]

#print axioms Bridge2.computable_clause

/-- The literal is visibly false: its position is inside the initial segments l (of ω) and s (of v),
both of the same length, and the bit there is different. -/
def falsified (l s : List Bool) (x : Lit) : Bool :=
  decide (x.1 < 2 * l.length) && !decide (join (s.getD · false) (l.getD · false) x.1 = x.2)

/-- The refuting method for H4: every possible initial segment of v of the length of l violates some
clause with number below the length. -/
def refuteH4 (l : List Bool) : Bool :=
  (CantorSpace.allLists l.length).all fun s => (List.range l.length).any fun j =>
    (clause (θ E) j).all fun x => falsified l s x

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem computable_refuteH4 : Computable (refuteH4 E) := by
  have hf : Primrec fun q : (List Bool × List Bool) × Lit => falsified q.1.1 q.1.2 q.2 := by
    have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    have hp : Primrec fun q : (List Bool × List Bool) × Lit => q.2.1 := Primrec.fst.comp Primrec.snd
    have hl : Primrec fun q : (List Bool × List Bool) × Lit => q.1.1 := Primrec.fst.comp Primrec.fst
    have hs : Primrec fun q : (List Bool × List Bool) × Lit => q.1.2 := Primrec.snd.comp Primrec.fst
    have hh := Primrec.nat_div.comp hp (Primrec.const 2)
    exact hand.comp (Primrec.nat_lt.decide.comp hp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hl)))
      (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.cond
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp hp (Primrec.const 2)) (Primrec.const 0))
        ((Primrec.list_getD false).comp hs hh) ((Primrec.list_getD false).comp hl hh))
        (Primrec.snd.comp Primrec.snd)))
  have h1 : Computable fun q : (List Bool × List Bool) × ℕ =>
      (clause (θ E) q.2).all fun x => falsified q.1.1 q.1.2 x :=
    CantorSpace.computable_list_all (f := fun q : (List Bool × List Bool) × ℕ => clause (θ E) q.2)
      (p := fun q x => falsified q.1.1 q.1.2 x) ((computable_clause E).comp Computable.snd)
      (hf.to_comp.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
  have h2 : Computable fun q : List Bool × List Bool => (List.range q.1.length).any fun j =>
      (clause (θ E) j).all fun x => falsified q.1 q.2 x :=
    CantorSpace.computable_list_any (f := fun q : List Bool × List Bool => List.range q.1.length)
      (p := fun q j => (clause (θ E) j).all fun x => falsified q.1 q.2 x)
      ((Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)).to_comp) h1.to₂
  exact CantorSpace.computable_list_all (f := fun l : List Bool => CantorSpace.allLists l.length)
    (p := fun l s => (List.range l.length).any fun j =>
      (clause (θ E) j).all fun x => falsified l s x)
    ((CantorSpace.primrec_allLists.comp Primrec.list_length).to_comp) h2.to₂

#print axioms Bridge2.computable_refuteH4

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem falsified_iff (ω v : ℕ → Bool) (n : ℕ) (s : List Bool) (hs : ∀ i < n, s.getD i false = v i)
    (x : Lit) : falsified (boolPrefix ω n) s x = true ↔ x.1 < 2 * n ∧ join v ω x.1 ≠ x.2 := by
  have hω : ∀ i < n, (boolPrefix ω n).getD i false = ω i := fun i hi => by
    simp [boolPrefix, List.getD_eq_getElem?_getD, hi]
  have hlen : (boolPrefix ω n).length = n := by simp [boolPrefix]
  simp only [falsified, hlen, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine and_congr_right fun hx => ?_
  have hx2 : x.1 / 2 < n := by omega
  simp only [join, hs _ hx2, hω _ hx2, ne_eq]

#print axioms Bridge2.falsified_iff

-- Auxiliary lemma for the clauses (Proposition 12, row H4).
theorem isClosed_exists (ω : ℕ → Bool) (P : Lit → Prop) (L : List Lit) :
    IsClosed {v : ℕ → Bool | ∃ x ∈ L, P x ∨ join v ω x.1 = x.2} := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.exists_mem_cons_iff, Set.ofPred_or]
    exact (isClosed_const.union
      (isClosed_eq (continuous_join ω l.1) continuous_const)).union ih

#print axioms Bridge2.isClosed_exists

/-- ω is outside H4 exactly when the method says so after finitely many answers. -/
theorem refuteH4_iff (ω : Behaviour) :
    ω ∉ _root_.H4 E ↔ ∃ n, refuteH4 E (boolPrefix ω n) = true := by
  have hlen : ∀ n, (boolPrefix ω n).length = n := fun n => by simp [boolPrefix]
  have hget : ∀ (v : ℕ → Bool) n, ∀ i < n, (boolPrefix v n).getD i false = v i := fun v n i hi => by
    simp [boolPrefix, List.getD_eq_getElem?_getD, hi]
  rw [mem_H4_iff, ← not_iff_not, not_not, not_exists]
  constructor
  · rintro ⟨v, hv⟩ n h
    simp only [refuteH4, hlen, List.all_eq_true, List.any_eq_true, CantorSpace.mem_allLists,
      List.mem_range] at h
    obtain ⟨j, -, hj⟩ := h (boolPrefix v n) (by simp [boolPrefix])
    obtain ⟨x, hx, h1⟩ := hv j
    exact ((falsified_iff ω v n _ (hget v n) x).1 (hj x hx)).2 h1
  · intro h
    -- the sets of the v that violate no clause visibly up to n: closed, decreasing, nonempty
    let F : ℕ → Set (ℕ → Bool) := fun n =>
      {v | ∀ j < n, ∃ x ∈ clause (θ E) j, 2 * n ≤ x.1 ∨ join v ω x.1 = x.2}
    have hcl : ∀ n, IsClosed (F n) := fun n => by
      simp only [F, Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_exists ω _ _
    have hne : ∀ n, (F n).Nonempty := fun n => by
      have hn := h n
      simp only [refuteH4, hlen, List.all_eq_true, List.any_eq_true, CantorSpace.mem_allLists,
        List.mem_range, not_forall, not_exists, not_and] at hn
      obtain ⟨s, -, hs⟩ := hn
      refine ⟨fun i => s.getD i false, fun j hj => ?_⟩
      obtain ⟨x, hx, h1⟩ := hs j hj
      refine ⟨x, hx, ?_⟩
      rw [falsified_iff ω (fun i => s.getD i false) n s (fun _ _ => rfl)] at h1
      by_contra h2
      rw [not_or, not_le] at h2
      exact h1 h2
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n v hv j hj => by
        obtain ⟨x, hx, h1⟩ := hv j (Nat.lt_succ_of_lt hj)
        exact ⟨x, hx, h1.imp (fun h => by omega) id⟩) hne (hcl 0).isCompact hcl
    refine ⟨v, fun j => ?_⟩
    obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ clause (θ E) j, x.1 < B := by
      generalize clause (θ E) j = L
      induction L with
      | nil => exact ⟨0, by simp⟩
      | cons l L ih =>
        obtain ⟨B, hB⟩ := ih
        refine ⟨B + l.1 + 1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := hB x hx; omega
    obtain ⟨x, hx, h1⟩ := Set.mem_iInter.1 hv (j + B + 1) j (by omega)
    refine ⟨x, hx, h1.resolve_left fun h2 => ?_⟩
    have := hB x hx; omega

#print axioms Bridge2.refuteH4_iff

/-- H4 of the specification is effectively refutable with certainty. -/
theorem H4_refutable : EffectivelyRefutableWithCertainty (_root_.H4 E) :=
  ⟨refuteH4 E, computable_refuteH4 E, fun ω => refuteH4_iff E ω⟩

#print axioms Bridge2.H4_refutable

/-! ## H4 excludes every machine -/

/-- From an element of the specification's H4 we get an element of the repository's H4 (indexed by
formula codes), computably. -/
theorem exists_repo_H4 {ω : Behaviour} (h : ω ∈ _root_.H4 E) (hc : Computable ω) :
    ∃ ω' ∈ Describability.H4, Computable ω' := by
  classical
  obtain ⟨M, hM, hω⟩ := exists_model_of_mem_H4 h
  obtain ⟨a⟩ := M.nonempty
  -- the index of a sentence with a given translation
  have hex : ∀ m, ∃ n, (!cb 0 (dec m) || decide (θ E n = m)) = true := fun m => by
    by_cases hm : cb 0 (dec m) = true
    · obtain ⟨φ, hφ⟩ := un_surj (dec m)
      obtain ⟨n, hn⟩ := E.sentence_complete φ ((spec_isArithSentence_iff φ).2
        (hφ ▸ (Formula.cb_iff 0 _).1 hm))
      exact ⟨n, by simp [θ, hn, hφ, enc_dec]⟩
    · exact ⟨0, by simp [Bool.eq_false_iff.2 hm]⟩
  have hcb : Primrec fun m : ℕ => cb 0 (dec m) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0))
  have hp : Computable₂ fun (m n : ℕ) => (!cb 0 (dec m) || decide (θ E n = m)) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp.comp
      (Primrec.not.comp (hcb.comp Primrec.fst)).to_comp
      (Primrec.eq.decide.to_comp.comp ((computable_θ E).comp Computable.snd) Computable.fst)
  obtain ⟨idx, hidx, hspec⟩ : ∃ idx : ℕ → ℕ, Computable idx ∧
      ∀ m, (!cb 0 (dec m) || decide (θ E (idx m) = m)) = true := by
    refine ⟨fun m => Nat.find (hex m), ?_, fun m => Nat.find_spec (hex m)⟩
    refine (Partrec.rfind (p := fun (m n : ℕ) => Part.some (!cb 0 (dec m) || decide (θ E n = m)))
      hp.partrec.to₂).of_eq fun m => Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩)
    · rw [Part.mem_some_iff, eq_comm]; exact Nat.find_spec (hex m)
    · rw [Part.mem_some_iff, eq_comm, Bool.eq_false_iff]; exact Nat.find_min (hex m) hk
  let ω' : ℕ → Bool := fun m => cb 0 (dec m) && ω (idx m)
  have hval : ∀ φ : Formula, φ.ClosedBelow 0 → (ω' (enc φ) = true ↔ ∀ ρ, SatM M ρ φ) := by
    intro φ hφ
    have h1 : cb 0 (dec (enc φ)) = true := by rw [dec_enc]; exact (Formula.cb_iff 0 φ).2 hφ
    have h2 := hspec (enc φ)
    simp only [h1, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
    have h3 : un (E.sentence (idx (enc φ))) = φ := by
      have := congrArg dec h2
      simpa [θ, dec_enc] using this
    simp only [ω', h1, Bool.true_and, hω, holds_iff, h3]
  have hcongr : ∀ φ : Formula, φ.ClosedBelow 0 → ∀ ρ ρ' : ℕ → M.Carrier,
      SatM M ρ φ → SatM M ρ' φ := fun φ hφ ρ ρ' h =>
    (satM_congr φ fun i hi => absurd ((closedBelow_iff 0 φ).1 hφ i hi) (Nat.not_lt_zero i)).1 h
  refine ⟨ω', ⟨fun n hn => ?_, fun σ hσ => ?_, fun F hF hp => ?_⟩, ?_⟩
  · have : cb 0 (dec n) = false := Bool.eq_false_iff.2 fun h => hn ((Formula.cb_iff 0 _).1 h)
    simp [ω', this]
  · by_cases h1 : SatM M (fun _ => a) σ
    · exact Or.inl ((hval σ hσ).2 fun ρ => hcongr σ hσ _ _ h1)
    · exact Or.inr ((hval (.neg σ) hσ).2 fun ρ h2 => h1 (hcongr σ hσ _ _ h2))
  · obtain ⟨ψ, hψ, h1⟩ := prov_soundM hM hp fun _ => a
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hψ
    exact h1 ((hval τ (hF τ hτ).1).1 (hF τ hτ).2 _)
  · exact (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp hcb.to_comp (hc.comp hidx)

#print axioms Bridge2.exists_repo_H4

/-- H4 of the specification excludes every machine. -/
theorem H4_excludesAll : ExcludesEveryMachine (_root_.H4 E) := fun _ h hc => by
  obtain ⟨ω', hω', hc'⟩ := exists_repo_H4 E h hc
  exact Describability.H4_excludes ω' hω' hc'

#print axioms Bridge2.H4_excludesAll

/-- True arithmetic belongs to H4 of the specification. -/
theorem H4_nonempty : (_root_.H4 E).Nonempty := by
  classical
  exact ⟨fun n => decide (∀ ρ, (E.sentence n).Holds standardArithmetic ρ),
    mem_H4_of_model E modelsPA_std fun n => by simp⟩

#print axioms Bridge2.H4_nonempty

end theory

end Bridge2
