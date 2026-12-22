import Describability.Tarski
import Describability.Thm9

/-!
# Sanity checks that the definitions are non-vacuous (not claims of the paper)
-/

namespace Describability

open Formula Term

/-- The sentence `∃x (x = S0)`. -/
def exOne : Sentence := ⟨.ex (.eq (.var 0) (.succ .zero)), by simp [Formula.ClosedBelow, Term.ClosedBelow]⟩

/-- The sentence `∃x (Sx = 0)`. -/
def exNeg : Sentence := ⟨.ex (.eq (.succ (.var 0)) .zero), by simp [Formula.ClosedBelow, Term.ClosedBelow]⟩

example : exOne.IsTrue := ⟨1, rfl⟩

example : ¬ exNeg.IsTrue := by
  rintro ⟨a, ha⟩
  exact Nat.succ_ne_zero _ ha

/-- On the sentence `∃x (x = S0)`, y* gives the least witness 1; hence so does the unique element
of H5. -/
example {y : Sentence → Bool × ℕ} (hy : H5 y) : y exOne = (true, 1) := by
  classical
  have ht : (y exOne).1 = true := (hy.t_iff_isTrue exOne).2 ⟨1, rfl⟩
  have hw := hy.ex_true _ exOne.2 ht
  -- the witness m: τ(m) is true, i.e. m = 1
  have h1 := (Formula.sat_inst _ 0 _ ρ₀).1 ((hy.t_iff_isTrue _).1 hw.1)
  simp [Formula.Sat, Term.eval, insertAt] at h1
  exact Prod.ext ht h1

end Describability

namespace Describability.CantorSpace

/-- Effective refutability is not a vacuous notion: `{ω | ω 0 = true}` is effectively surely
refutable. -/
example : EffSurelyRefutable {ω : Cantor | ω 0 = true} := by
  refine ⟨fun l => decide (l.head? = some false),
    (Primrec.eq.decide.comp Primrec.list_head? (Primrec.const _)).to_comp, fun ω => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
  constructor
  · intro h; exact ⟨1, by simp [pref, h]⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp [pref] at hn
    | succ n => simpa [pref, List.ofFn_succ] using hn

end Describability.CantorSpace
