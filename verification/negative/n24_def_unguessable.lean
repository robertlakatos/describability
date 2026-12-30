import Describability

/-! The statement of `spec_19b_CHSH` is unchanged, but "computable" is dropped from the definition of an unguessable input.
The variant is false (`Negative.n24_def_unguessable`), and Comparator must reject it: it compares the definitions
too. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- As in `Challenge.lean`. -/
abbrev QuestionProfile (d : ℕ) (Q : Type) := Fin d → Q

/-- As in `Challenge.lean`. -/
abbrev AnswerTable (d : ℕ) (Q A : Type) := Fin d → Q → A

/-- As in `Challenge.lean`. -/
abbrev Game (d : ℕ) (Q A Question : Type) :=
  AnswerTable d Q A → Question → Bool

/-- As in `Challenge.lean`. -/
abbrev LocalModel (d : ℕ) (Q A Question : Type) :=
  List Question → AnswerTable d Q A

/-- As in `Challenge.lean`. -/
def questionHistory {Question : Type} (z : ℕ → Question) (n : ℕ) : List Question :=
  (List.range n).map z

/-- As in `Challenge.lean`, changed. -/
def Unguessable {Question : Type} [Primcodable Question]
    (z : ℕ → Question) : Prop :=
  ∀ g : List Question → Question,
    ∃ n, g (questionHistory z n) = z n

/-- As in `Challenge.lean`. -/
def WinsEveryRound {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : Prop :=
  ∀ n, G (M (questionHistory z n)) (z n) = true

/-- As in `Challenge.lean`. -/
def boolXor (a b : Bool) : Bool := if a then !b else b

/-- As in `Challenge.lean`. -/
def chshGame (t : AnswerTable 2 Bool Bool) (q : Bool × Bool) : Bool :=
  decide (boolXor (t 0 q.1) (t 1 q.2) = (q.1 && q.2))

/-- As in `Challenge.lean`. -/
noncomputable instance primcodableFinArrow {α β : Type} [Fintype α] [DecidableEq α]
    [Primcodable β] : Primcodable (α → β) :=
  Primcodable.ofEquiv (Fin (Fintype.card α) → β) ((Fintype.equivFin α).arrowCongr (Equiv.refl β))

/-- Unchanged statement over a wrong definition. -/
theorem spec_19b_CHSH (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 2 Bool Bool (Bool × Bool),
      Computable M ∧ WinsEveryRound chshGame z M) ↔ ¬ Unguessable z := by
  sorry

/-- The variant is false. -/
theorem Negative.n24_def_unguessable : ¬ type_of% @spec_19b_CHSH := by
  intro h
  let β : Measure (Bool × Bool) := (4⁻¹ : ENNReal) • Measure.count
  have : IsProbabilityMeasure β := ⟨by
    simp [β, Measure.count_apply_finite, ENNReal.inv_mul_cancel]⟩
  obtain ⟨z, hz⟩ := (Bell.unguessable_ae β fun q => by simp [β]).exists
  -- under the wrong definition no z is unguessable: some rule is always wrong
  obtain ⟨M, hM, hw⟩ := (h z).2 fun hu => by
    obtain ⟨n, hn⟩ := hu fun l => (!(z l.length).1, true)
    simp [questionHistory, Prod.ext_iff] at hn
  have hp : ∀ n, questionHistory z n = prefN z n := fun n =>
    List.ext_getElem (by simp [questionHistory, prefN]) fun i _ _ => by simp [questionHistory, prefN]
  refine Bell.certifies_nonmachine (G := ⟨chshGame⟩) (z := z) (A := M) ?_ hz (fun n => ?_) hM
  · intro t
    have : ∀ t : AnswerTable 2 Bool Bool, ∃ q, chshGame t q = false := by decide
    exact this t
  · have := hw n
    rwa [hp] at this

#print axioms Negative.n24_def_unguessable
