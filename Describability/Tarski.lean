import Mathlib

/-!
# Goal 1: uniqueness of the Tarski certificate (the logical core of Proposition 13 of the paper)

Based on Section 4.4 of the paper (Tarski certificate, Proposition 13).

Formalized part: hypothesis H5 consists of exactly one element, and this element gives the truth
value for every sentence, and the least witness for true existential sentences.

The rest of Proposition 13 is in the file `Prop13.lean` (built on the Gödel numbering of
`Godel.lean`): the computable enumeration of the sentences, the indexed form of H5, effective sure
refutability, and the fact that H5 excludes all machines exactly when χ_TA is not computable.
Here the behaviour is a function defined directly on sentences.
-/

namespace Describability

/-! ## Syntax -/

/-- Terms of arithmetic: 0, S, +, ·, and variables with de Bruijn indices. -/
inductive Term : Type
  | zero : Term
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | var : ℕ → Term
  deriving DecidableEq

/-- Formulas with the symbols ¬, ∧, ∃; an atomic formula is the equality or the `<` relation of
two terms. The bound variable of `ex φ` is the variable with index 0 in `φ`. -/
inductive Formula : Type
  | eq : Term → Term → Formula
  | lt : Term → Term → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | ex : Formula → Formula
  deriving DecidableEq

namespace Term

/-- The numeral `m`: `S(S(…S(0)))`. -/
def numeral : ℕ → Term
  | 0 => zero
  | m + 1 => succ (numeral m)

/-- The value of a term in ℕ under the variable assignment `ρ`. -/
def eval (ρ : ℕ → ℕ) : Term → ℕ
  | zero => 0
  | succ t => t.eval ρ + 1
  | add a b => a.eval ρ + b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ
  | var i => ρ i

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
@[simp] theorem eval_numeral (ρ : ℕ → ℕ) (m : ℕ) : (numeral m).eval ρ = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [numeral, eval, ih]

#print axioms Describability.Term.eval_numeral

/-- Every variable of the term is `< k`. -/
def ClosedBelow (k : ℕ) : Term → Prop
  | zero => True
  | succ t => t.ClosedBelow k
  | add a b => a.ClosedBelow k ∧ b.ClosedBelow k
  | mul a b => a.ClosedBelow k ∧ b.ClosedBelow k
  | var i => i < k

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
theorem closedBelow_numeral (k m : ℕ) : (numeral m).ClosedBelow k := by
  induction m with
  | zero => trivial
  | succ m ih => exact ih

#print axioms Describability.Term.closedBelow_numeral

/-- Writes the numeral `m` in place of the variable with index `k`; moves the variables with
larger index down by one (since a quantifier disappears). The inserted term is closed, so it need
not be shifted. -/
def inst (k m : ℕ) : Term → Term
  | zero => zero
  | succ t => succ (t.inst k m)
  | add a b => add (a.inst k m) (b.inst k m)
  | mul a b => mul (a.inst k m) (b.inst k m)
  | var i => if i < k then var i else if i = k then numeral m else var (i - 1)

end Term

/-- Inserts the value `m` into the assignment at position `k`. -/
def insertAt (k m : ℕ) (ρ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < k then ρ i else if i = k then m else ρ (i - 1)

/-- Extending the assignment with a new variable of index 0 (stepping under a quantifier). -/
def scons (a : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => ρ i

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
theorem insertAt_succ_scons (k m a : ℕ) (ρ : ℕ → ℕ) :
    insertAt (k + 1) m (scons a ρ) = scons a (insertAt k m ρ) := by
  funext i
  cases i with
  | zero => simp [insertAt, scons]
  | succ i =>
    simp only [insertAt, scons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
      Nat.add_sub_cancel]
    split_ifs with h1 h2
    · rfl
    · rfl
    · cases i with
      | zero => omega
      | succ j => rfl

#print axioms Describability.insertAt_succ_scons

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
theorem Term.eval_inst (ρ : ℕ → ℕ) (k m : ℕ) (t : Term) :
    (t.inst k m).eval ρ = t.eval (insertAt k m ρ) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [inst, eval, ih]
  | add a b iha ihb => simp [inst, eval, iha, ihb]
  | mul a b iha ihb => simp [inst, eval, iha, ihb]
  | var i =>
    by_cases h1 : i < k
    · simp [inst, eval, insertAt, h1]
    · by_cases h2 : i = k
      · simp [inst, eval, insertAt, h2]
      · simp [inst, eval, insertAt, h1, h2]

#print axioms Describability.Term.eval_inst

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
theorem Term.closedBelow_inst {k : ℕ} (m : ℕ) {t : Term} (h : t.ClosedBelow (k + 1)) :
    (t.inst k m).ClosedBelow k := by
  induction t with
  | zero => trivial
  | succ t ih => exact ih h
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | var i =>
    simp only [inst]
    split_ifs with h1 h2
    · exact h1
    · exact closedBelow_numeral k m
    · simp only [ClosedBelow] at h; omega

#print axioms Describability.Term.closedBelow_inst

namespace Formula

/-- Standard truth in ℕ, under the variable assignment `ρ`. -/
def Sat : (ℕ → ℕ) → Formula → Prop
  | ρ, eq a b => a.eval ρ = b.eval ρ
  | ρ, lt a b => a.eval ρ < b.eval ρ
  | ρ, neg φ => ¬ Sat ρ φ
  | ρ, and φ ψ => Sat ρ φ ∧ Sat ρ ψ
  | ρ, ex φ => ∃ a, Sat (scons a ρ) φ

/-- Every free variable of the formula is `< k`. -/
def ClosedBelow (k : ℕ) : Formula → Prop
  | eq a b => a.ClosedBelow k ∧ b.ClosedBelow k
  | lt a b => a.ClosedBelow k ∧ b.ClosedBelow k
  | neg φ => φ.ClosedBelow k
  | and φ ψ => φ.ClosedBelow k ∧ ψ.ClosedBelow k
  | ex φ => φ.ClosedBelow (k + 1)

/-- Substitution: the numeral `m` is put in place of the free variable with index `k`. -/
def inst (k m : ℕ) : Formula → Formula
  | eq a b => eq (a.inst k m) (b.inst k m)
  | lt a b => lt (a.inst k m) (b.inst k m)
  | neg φ => neg (φ.inst k m)
  | and φ ψ => and (φ.inst k m) (ψ.inst k m)
  | ex φ => ex (φ.inst (k + 1) m)

/-- The number of logical symbols (¬, ∧, ∃). -/
def size : Formula → ℕ
  | eq _ _ => 0
  | lt _ _ => 0
  | neg φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | ex φ => φ.size + 1

/-- Atomic formula. -/
def IsAtom : Formula → Prop
  | eq _ _ => True
  | lt _ _ => True
  | _ => False

/-- Formula of the form ∃. -/
def IsEx : Formula → Prop
  | ex _ => True
  | _ => False

/-- Substitution lemma. -/
theorem sat_inst (φ : Formula) (k m : ℕ) (ρ : ℕ → ℕ) :
    Sat ρ (φ.inst k m) ↔ Sat (insertAt k m ρ) φ := by
  induction φ generalizing k ρ with
  | eq a b => simp [inst, Sat, Term.eval_inst]
  | lt a b => simp [inst, Sat, Term.eval_inst]
  | neg φ ih => simp [inst, Sat, ih]
  | and φ ψ ihφ ihψ => simp [inst, Sat, ihφ, ihψ]
  | ex φ ih => simp [inst, Sat, ih, insertAt_succ_scons]

#print axioms Describability.Formula.sat_inst

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
theorem closedBelow_inst {k : ℕ} (m : ℕ) {φ : Formula} (h : φ.ClosedBelow (k + 1)) :
    (φ.inst k m).ClosedBelow k := by
  induction φ generalizing k with
  | eq a b => exact ⟨Term.closedBelow_inst m h.1, Term.closedBelow_inst m h.2⟩
  | lt a b => exact ⟨Term.closedBelow_inst m h.1, Term.closedBelow_inst m h.2⟩
  | neg φ ih => exact ih h
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | ex φ ih => exact ih (k := k + 1) h

#print axioms Describability.Formula.closedBelow_inst

/-- (The separate lemma requested in item (b) of the task.) Substitution does not change the
number of logical symbols. -/
theorem size_inst (φ : Formula) (k m : ℕ) : (φ.inst k m).size = φ.size := by
  induction φ generalizing k with
  | eq a b => rfl
  | lt a b => rfl
  | neg φ ih => simp [inst, size, ih]
  | and φ ψ ihφ ihψ => simp [inst, size, ihφ, ihψ]
  | ex φ ih => simp [inst, size, ih]

#print axioms Describability.Formula.size_inst

end Formula

open Formula

/-- Sentence: a closed formula (it has no free variables). -/
abbrev Sentence : Type := {φ : Formula // φ.ClosedBelow 0}

/-- The all-0 assignment; the truth of closed formulas does not depend on the assignment, but we
do not even need this: truth is defined with this assignment. -/
def ρ₀ : ℕ → ℕ := fun _ => 0

namespace Sentence

/-- Truth of a sentence in ℕ. -/
def IsTrue (σ : Sentence) : Prop := Formula.Sat ρ₀ σ.1

/-- From the sentence `∃x τ(x)`, the sentence `τ(m)` (τ(m) in the notation of the paper). -/
def exInst (τ : Formula) (h : (Formula.ex τ).ClosedBelow 0) (m : ℕ) : Sentence :=
  ⟨τ.inst 0 m, Formula.closedBelow_inst m h⟩

-- Auxiliary lemma for the logical core of Proposition 13 (Tarski certificate); no separate counterpart in the paper (formalization tool).
theorem insertAt_zero_ρ₀ (m : ℕ) : insertAt 0 m ρ₀ = scons m ρ₀ := by
  funext i
  cases i <;> simp [insertAt, scons, ρ₀]

#print axioms Describability.Sentence.insertAt_zero_ρ₀

/-- `∃x τ(x)` is true exactly when `τ(m)` is true for some `m`. -/
theorem isTrue_ex (τ : Formula) (h : (Formula.ex τ).ClosedBelow 0) :
    IsTrue ⟨.ex τ, h⟩ ↔ ∃ m, IsTrue (exInst τ h m) := by
  simp [IsTrue, exInst, Formula.Sat, Formula.sat_inst, insertAt_zero_ρ₀]

#print axioms Describability.Sentence.isTrue_ex

end Sentence

open Sentence

/-- Hypothesis H5 (Section 4.4 of the paper, conditions 1–5). The behaviour is
`y : Sentence → Bool × ℕ`: `(y σ).1` is the truth value (tₙ), `(y σ).2` is the witness (wₙ).

Deviation from the paper: in the paper the behaviour is a sequence y ∈ ℕ^ℕ, indexed by a computable
enumeration σ₀, σ₁, … of the sentences, with the pair (tₙ, wₙ) coded into a natural number. Here
the behaviour is a function defined directly on sentences; the enumeration and the coding are only
a renaming, irrelevant for membership in H5 and for uniqueness. -/
structure H5 (y : Sentence → Bool × ℕ) : Prop where
  /-- Condition 1: for an atomic sentence, t is the truth value of the sentence. -/
  atom : ∀ σ : Sentence, σ.1.IsAtom → ((y σ).1 = true ↔ σ.IsTrue)
  /-- Condition 2: if σ = ¬ρ then t(σ) = not t(ρ). -/
  neg : ∀ (ρ : Formula) (h : (Formula.neg ρ).ClosedBelow 0),
    (y ⟨.neg ρ, h⟩).1 = !(y ⟨ρ, h⟩).1
  /-- Condition 3: if σ = ρ ∧ π then t(σ) = t(ρ) && t(π). -/
  and : ∀ (ρ π : Formula) (h : (Formula.and ρ π).ClosedBelow 0),
    (y ⟨.and ρ π, h⟩).1 = ((y ⟨ρ, h.1⟩).1 && (y ⟨π, h.2⟩).1)
  /-- Condition 4, case t(σ) = true: the answer for τ(w(σ)) is true, and false for every
  m < w(σ). -/
  ex_true : ∀ (τ : Formula) (h : (Formula.ex τ).ClosedBelow 0),
    (y ⟨.ex τ, h⟩).1 = true →
      (y (exInst τ h (y ⟨.ex τ, h⟩).2)).1 = true ∧
      ∀ m < (y ⟨.ex τ, h⟩).2, (y (exInst τ h m)).1 = false
  /-- Condition 4, case t(σ) = false: the answer for τ(m) is false for every m. -/
  ex_false : ∀ (τ : Formula) (h : (Formula.ex τ).ClosedBelow 0),
    (y ⟨.ex τ, h⟩).1 = false → ∀ m, (y (exInst τ h m)).1 = false
  /-- Condition 5: if σ is not of the form ∃, or t(σ) = false, then w(σ) = 0. -/
  w_zero : ∀ σ : Sentence, (¬ σ.1.IsEx ∨ (y σ).1 = false) → (y σ).2 = 0

open Classical in
/-- The least witness: for a true sentence `∃x τ(x)`, the least `m` for which `τ(m)` is true
(`Nat.find`); 0 in every other case. -/
noncomputable def wStar : (φ : Formula) → φ.ClosedBelow 0 → ℕ
  | .ex τ, h => if hs : ∃ m, IsTrue (exInst τ h m) then Nat.find hs else 0
  | .eq _ _, _ => 0
  | .lt _ _, _ => 0
  | .neg _, _ => 0
  | .and _ _, _ => 0

open Classical in
/-- y*: t = truth value, w = least witness. -/
noncomputable def yStar (σ : Sentence) : Bool × ℕ :=
  (decide σ.IsTrue, wStar σ.1 σ.2)

/-- In the paper: Proposition 13, "The sequence y* consisting of the truth values and the least
witnesses obviously satisfies the conditions" (item 1(a) of the task). -/
theorem yStar_H5 : H5 yStar := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- condition 1
    intro σ _
    simp [yStar]
  · -- condition 2
    intro ρ h
    simp only [yStar, IsTrue, Formula.Sat]
    by_cases hs : Sat ρ₀ ρ <;> simp [hs]
  · -- condition 3
    intro ρ π h
    simp only [yStar, IsTrue, Formula.Sat]
    by_cases hs : Sat ρ₀ ρ <;> by_cases hp : Sat ρ₀ π <;> simp [hs, hp]
  · -- condition 4, true case
    intro τ h ht
    have hσ : IsTrue ⟨.ex τ, h⟩ := by simpa [yStar] using ht
    have hs : ∃ m, IsTrue (exInst τ h m) := (isTrue_ex τ h).1 hσ
    have hw : (yStar ⟨.ex τ, h⟩).2 = Nat.find hs := by
      simp [yStar, wStar, hs]
    rw [hw]
    refine ⟨?_, ?_⟩
    · simpa [yStar] using Nat.find_spec hs
    · intro m hm
      simpa [yStar] using Nat.find_min hs hm
  · -- condition 4, false case
    intro τ h hf m
    have hσ : ¬ IsTrue ⟨.ex τ, h⟩ := by simpa [yStar] using hf
    rw [isTrue_ex, not_exists] at hσ
    simpa [yStar] using hσ m
  · -- condition 5
    rintro ⟨φ, h⟩ hc
    cases φ with
    | ex τ =>
      rcases hc with hc | hc
      · exact absurd trivial hc
      · have hσ : ¬ IsTrue ⟨.ex τ, h⟩ := by simpa [yStar] using hc
        rw [isTrue_ex] at hσ
        simp [yStar, wStar, hσ]
    | eq _ _ => rfl
    | lt _ _ => rfl
    | neg _ => rfl
    | and _ _ => rfl

#print axioms Describability.yStar_H5

/-- In the paper: Proposition 13, item 1(c) of the task: in every element of H5,
t(σ) = true ⇔ σ is true. The proof is the induction on the number of logical symbols
(`Formula.size`) described in the paper, where in the ∃ step the lemma `size_inst` ensures that
τ(m) contains fewer logical symbols. -/
theorem H5.t_iff_isTrue {y : Sentence → Bool × ℕ} (hy : H5 y) (σ : Sentence) :
    (y σ).1 = true ↔ σ.IsTrue := by
  -- strong induction on the number of logical symbols
  suffices key : ∀ n, ∀ φ (h : φ.ClosedBelow 0), φ.size = n →
      ((y ⟨φ, h⟩).1 = true ↔ IsTrue ⟨φ, h⟩) from key _ σ.1 σ.2 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro φ h hn
  cases φ with
  | eq a b => exact hy.atom ⟨_, h⟩ trivial
  | lt a b => exact hy.atom ⟨_, h⟩ trivial
  | neg ρ =>
    have ihρ := ih ρ.size (by simp [Formula.size] at hn; omega) ρ h rfl
    rw [hy.neg ρ h]
    simp only [IsTrue, Formula.Sat] at ihρ ⊢
    rw [← ihρ]
    simp
  | and ρ π =>
    have ihρ := ih ρ.size (by simp [Formula.size] at hn; omega) ρ h.1 rfl
    have ihπ := ih π.size (by simp [Formula.size] at hn; omega) π h.2 rfl
    rw [hy.and ρ π h]
    simp only [IsTrue, Formula.Sat] at ihρ ihπ ⊢
    rw [← ihρ, ← ihπ]
    simp
  | ex τ =>
    -- the number of logical symbols of τ(m) is less than that of ∃x τ(x)
    have ihm : ∀ m, ((y (exInst τ h m)).1 = true ↔ IsTrue (exInst τ h m)) := by
      intro m
      exact ih τ.size (by simp [Formula.size] at hn; omega) _ _
        (Formula.size_inst τ 0 m)
    rw [isTrue_ex]
    constructor
    · intro ht
      exact ⟨_, (ihm _).1 (hy.ex_true τ h ht).1⟩
    · rintro ⟨m, hm⟩
      by_contra hf
      have hf' : (y ⟨.ex τ, h⟩).1 = false := by simpa using hf
      have := hy.ex_false τ h hf' m
      have := (ihm m).2 hm
      simp_all

#print axioms Describability.H5.t_iff_isTrue

/-- In the paper: Proposition 13, "H5 consists of a single element" – item 1(b) of the task:
if y satisfies H5, then y = y*. -/
theorem H5.eq_yStar {y : Sentence → Bool × ℕ} (hy : H5 y) : y = yStar := by
  classical
  funext σ
  have ht : (y σ).1 = (yStar σ).1 := by
    have h1 := hy.t_iff_isTrue σ
    have h2 := yStar_H5.t_iff_isTrue σ
    cases h : (y σ).1 <;> cases h' : (yStar σ).1 <;> simp_all
  refine Prod.ext ht ?_
  obtain ⟨φ, h⟩ := σ
  cases φ with
  | ex τ =>
    cases hb : (y ⟨.ex τ, h⟩).1 with
    | false =>
      have h0 := yStar_H5.w_zero ⟨.ex τ, h⟩ (Or.inr (by rw [← ht]; exact hb))
      rw [hy.w_zero _ (Or.inr hb), h0]
    | true =>
      -- t = true: the witness is the least m for which τ(m) is true
      have hs := (hy.ex_true τ h hb)
      have hσ : IsTrue ⟨.ex τ, h⟩ := (hy.t_iff_isTrue _).1 hb
      have hex : ∃ m, IsTrue (exInst τ h m) := (isTrue_ex τ h).1 hσ
      have hw : (yStar ⟨.ex τ, h⟩).2 = Nat.find hex := by
        simp [yStar, wStar, hex]
      rw [hw]
      apply le_antisymm
      · by_contra hlt
        rw [not_le] at hlt
        have h1 := hs.2 _ hlt
        have h2 := (hy.t_iff_isTrue _).2 (Nat.find_spec hex)
        simp_all
      · apply Nat.find_min'
        exact (hy.t_iff_isTrue _).1 hs.1
  | eq _ _ => rw [hy.w_zero _ (Or.inl id), yStar_H5.w_zero _ (Or.inl id)]
  | lt _ _ => rw [hy.w_zero _ (Or.inl id), yStar_H5.w_zero _ (Or.inl id)]
  | neg _ => rw [hy.w_zero _ (Or.inl id), yStar_H5.w_zero _ (Or.inl id)]
  | and _ _ => rw [hy.w_zero _ (Or.inl id), yStar_H5.w_zero _ (Or.inl id)]

#print axioms Describability.H5.eq_yStar

/-- In the paper: the first sentence of Proposition 13, summarized: H5 has exactly one element,
namely {y*}. -/
theorem H5_eq_singleton : {y | H5 y} = {yStar} := by
  ext y
  exact ⟨fun hy => hy.eq_yStar, fun h => h ▸ yStar_H5⟩

#print axioms Describability.H5_eq_singleton

/-- Item 1(c) of the task, under a separate name: if H5(y) then t(σ) = true ⇔ σ is true. -/
theorem H5_t_iff_isTrue {y : Sentence → Bool × ℕ} (hy : H5 y) (σ : Sentence) :
    (y σ).1 = true ↔ σ.IsTrue :=
  hy.t_iff_isTrue σ

#print axioms Describability.H5_t_iff_isTrue

end Describability

