import Describability.OracleThm14
import Describability.Reindexing
import Describability.RelTools

/-!
# Supplements to the oracle files

Two statements added after the review of Round 15. The review found that `oracle_goes_beyond` says
"there is a function f" where its comment speaks of Kleene's O, and that `baire_gap` is about
(Bool × ℕ)^ℕ where its comment speaks of ℕ^ℕ. Those theorems are unchanged; the versions that say
what the comments said are here.
-/

namespace Describability.Oracle

open Set Describability.CantorSpace

/-- In the paper: Corollary 15 does not survive an oracle, for Kleene's O itself: the characteristic
function of O has no format that a computable judge surely refutes or verifies in the limit, but it
has one that some oracle judge surely refutes. (`oracle_goes_beyond` with the function named.)

Label: known; see `every_function_certifiable`. -/
theorem oracle_goes_beyond_chiO :
    (¬ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat chiO Φ H ∧ (EffSurelyRefutableN H ∨ EffLimitVerifiableN H)) ∧
    ∃ (x : ℕ → ℕ) (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat chiO Φ H ∧ EffSurelyRefutableRel x H :=
  ⟨thm14b_special (α := ℕ) chiO_not_hyperarithmetic, every_function_certifiable chiO⟩

#print axioms Describability.Oracle.oracle_goes_beyond_chiO

/-- In the paper: Section 5.3, Baire space, the gap, in ℕ^ℕ: some y ∈ ℕ^ℕ is singled out by a judge
with any oracle whatever (even a computable one), yet y is not computable from any computable x. So
the equivalence of `singleton_refutable_iff` fails in ℕ^ℕ. (`baire_gap` with answers in ℕ.)

Label: known: Moschovakis (2009), 3E.16. -/
theorem baire_gap_nat : ∃ y : ℕ → ℕ, (∀ x, EffSurelyRefutableRel x ({y} : Set (ℕ → ℕ))) ∧
    ∀ x : ℕ → ℕ, Computable x → ¬ RecFn x y := by
  have hy := SentEnum.H5P_eq_singleton sentEnumStd
  refine ⟨_, fun x => refutableRel_of_eff x (hy ▸ SentEnum.prop13_refutableP sentEnumStd),
    fun x hx h => ?_⟩
  exact SentEnum.prop13_excludesP sentEnumStd _ (hy ▸ mem_singleton _) (RecFn.computable hx h)

#print axioms Describability.Oracle.baire_gap_nat

end Describability.Oracle
