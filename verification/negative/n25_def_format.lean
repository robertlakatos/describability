import Describability

/-! The statement of `spec_14` is unchanged, but the definition of a witness format no longer asks for a non-empty H.
The variant is false (`Negative.n25_def_format`), and Comparator must reject it: it compares the definitions
too. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- As in `Challenge.lean`. -/
abbrev NatBehaviour := ℕ → ℕ

/-- As in `Challenge.lean`. -/
def natPrefix (y : NatBehaviour) (n : ℕ) : List ℕ :=
  (List.range n).map y

/-- As in `Challenge.lean`. -/
structure TuringFunctional where
  run : List ℕ × ℕ → Option ℕ
  computable_run : Computable run
  coherent : ∀ (s t : List ℕ) (n a : ℕ),
    (∃ u, t = s ++ u) → run (s, n) = some a → run (t, n) = some a

/-- As in `Challenge.lean`, changed. -/
def IsWitnessFormat (f : ℕ → ℕ) (Φ : TuringFunctional)
    (H : Set NatBehaviour) : Prop :=
  ∀ y, y ∈ H → ∀ n, ∃ k,
    Φ.run (natPrefix y k, n) = some (f n)

/-- As in `Challenge.lean`. -/
abbrev NatMethod := List ℕ → Bool

/-- As in `Challenge.lean`. -/
def EffectivelyRefutableNatWithCertainty (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, Computable M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true

/-- As in `Challenge.lean`. -/
def Sigma11Definable {α : Type} [Primcodable α] (A : Set α) : Prop :=
  ∃ T : α × List ℕ → Bool, Computable T ∧
    ∀ a, a ∈ A ↔ ∃ x : NatBehaviour,
      ∀ n, T (a, natPrefix x n) = true

/-- As in `Challenge.lean`. -/
def Delta11Definable {α : Type} [Primcodable α] (A : Set α) : Prop :=
  Sigma11Definable A ∧ Sigma11Definable (Aᶜ)

/-- As in `Challenge.lean`. -/
def Hyperarithmetical (f : ℕ → ℕ) : Prop :=
  Delta11Definable {p : ℕ × ℕ | f p.1 = p.2}

/-- As in `Challenge.lean`. -/
def HasEffectivelyRefutableWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
    IsWitnessFormat f Φ H ∧ EffectivelyRefutableNatWithCertainty H

/-- Unchanged statement over a wrong definition. -/
theorem spec_14 (f : ℕ → ℕ) :
    HasEffectivelyRefutableWitnessFormat f ↔ Hyperarithmetical f := by
  sorry

/-- The variant is false. -/
theorem Negative.n25_def_format : ¬ type_of% @spec_14 := by
  intro h
  have hp : ∀ (y : ℕ → ℕ) n, natPrefix y n = prefN y n := fun y n =>
    List.ext_getElem (by simp [natPrefix, prefN]) fun i _ _ => by simp [natPrefix, prefN]
  have hs : ∀ A : Set (ℕ × ℕ), Sigma11Definable A → Sigma11 A := fun A ⟨T, hT, h⟩ =>
    ⟨fun a l => T (a, l), hT, fun a => by simpa only [hp] using h a⟩
  have hc : Hyperarithmetical chiW := (h chiW).1 ⟨⟨fun _ => none, Computable.const _,
    fun _ _ _ _ _ h => h⟩, ∅, fun _ h => h.elim, fun _ => true, Computable.const true,
    fun y => ⟨fun _ => ⟨0, rfl⟩, fun _ h => h.elim⟩⟩
  exact chiW_not_hyperarithmetic ⟨hs _ hc.1, hs _ hc.2⟩

#print axioms Negative.n25_def_format
