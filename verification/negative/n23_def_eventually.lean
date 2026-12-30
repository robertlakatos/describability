import Describability

/-! The statement of `spec_22a` is unchanged, but "from some point on" in the definition of verification in the limit became "once".
The variant is false (`Negative.n23_def_eventually`), and Comparator must reject it: it compares the definitions
too. -/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- As in `Challenge.lean`. -/
abbrev Behaviour := ℕ → Bool

/-- As in `Challenge.lean`. -/
def boolPrefix (ω : Behaviour) (n : ℕ) : List Bool :=
  (List.range n).map ω

/-- As in `Challenge.lean`. -/
abbrev Method := List Bool → Bool

/-- As in `Challenge.lean`, changed. -/
def EventuallySaysYes (M : Method) (ω : Behaviour) : Prop :=
  ∃ n, M (boolPrefix ω n) = true

/-- As in `Challenge.lean`. -/
def VerifiesInLimit (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ EventuallySaysYes M ω

/-- As in `Challenge.lean`. -/
def K : Set Behaviour := {ω | Computable ω}

/-- Unchanged statement over a wrong definition. -/
theorem spec_22a : ∃ M : Method, ¬ Computable M ∧ VerifiesInLimit M K := by
  sorry

/-- The variant is false. -/
theorem Negative.n23_def_eventually : ¬ type_of% @spec_22a := by
  rintro ⟨M, -, hM⟩
  obtain ⟨n, hn⟩ := (hM fun _ => false).1 (Computable.const false)
  -- a non-computable behaviour with the same first n answers gets the same yes
  obtain ⟨ω, hω, hc⟩ := MachineSide.exists_not_recFn (fun _ => 0) (boolPrefix (fun _ => false) n)
  refine hc (Oracle.RecFn.of_computable _ ((hM ω).2 ⟨n, ?_⟩))
  have h1 : CantorSpace.pref ω (boolPrefix (fun _ => false) n).length =
    boolPrefix (fun _ => false) n := hω
  rw [show (boolPrefix (fun _ => false) n).length = n by simp [boolPrefix]] at h1
  rw [show boolPrefix ω n = boolPrefix (fun _ => false) n by
    rw [← h1]; exact List.ext_getElem (by simp [boolPrefix, CantorSpace.pref])
      fun i _ _ => by simp [boolPrefix, CantorSpace.pref]]
  exact hn

#print axioms Negative.n23_def_eventually
