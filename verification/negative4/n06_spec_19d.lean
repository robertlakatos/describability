import NonVacuity4

/-! Deliberately wrong variant of `spec_19d`: one question is enough.
The variant is false (`Negative4.n06_spec_19d`), and Comparator must reject it. -/

open MeasureTheory
open scoped ENNReal
open NonVacuity4

/-- Wrong on purpose. -/
theorem spec_19d {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (hcard : 1 ≤ Fintype.card Question)
    (z : ℕ → Question) (hu : Unguessable z) :
    ¬ Computable z ∧
      ¬ ∃ M : QuestionMethod Question,
        QuestionVerifiesInLimit M {w : ℕ → Question | Unguessable w} := by
  sorry

/-- The variant is false. -/
theorem Negative4.n06_spec_19d : ¬ type_of% @spec_19d := by
  intro h
  exact (h (Question := Unit) (by simp) (fun _ => ()) (unit_unguessable _).1).1
    (unit_unguessable _).2

#print axioms Negative4.n06_spec_19d
