import Bridge6Cor15
import Bridge6Jump
import Solution6a

/-!
# The statements of `Challenge6b.lean` that use the register machine, proved

`Challenge6b.lean` imports `Challenge6.lean`, which does not compile as received (see `Solution6.lean`), so Comparator
cannot be run on it. The statements here are word for word those of the file. The other three statements of the file do
not need the machine; they are in `Challenge6a.lean` and, proved, in `Solution6a.lean`, which is imported here.
-/

open MeasureTheory
open scoped ENNReal

namespace Part6

open Classical in
/-- “W is Π¹₁-complete, is not Σ¹₁ or hyperarithmetical, and has no witness format effectively refutable with certainty or verifiable in the limit.” (Corollary 15, B.15) -/
theorem spec_15_W :
    Pi11Complete W ∧ ¬ Sigma11Definable W ∧ ¬ Delta11Definable W ∧
      ¬ Hyperarithmetical (fun n => if n ∈ W then 1 else 0) ∧
      ¬ HasEffectivelyRefutableWitnessFormat (fun n => if n ∈ W then 1 else 0) ∧
      ¬ HasEffectivelyLimitWitnessFormat (fun n => if n ∈ W then 1 else 0) :=
  Bridge6.cor15_of_complete Bridge6.complete_W fun n => by split_ifs with h <;> simp [h]

#print axioms Part6.spec_15_W

/-- “Kleene's O is Π¹₁-complete, is not Σ¹₁ or hyperarithmetical, and has no witness format effectively refutable with certainty or verifiable in the limit.” (Corollary 15, B.15) -/
theorem spec_15_O :
    Pi11Complete KleeneO ∧ ¬ Sigma11Definable KleeneO ∧ ¬ Delta11Definable KleeneO ∧
      ¬ Hyperarithmetical KleeneOCharacteristic ∧
      ¬ HasEffectivelyRefutableWitnessFormat KleeneOCharacteristic ∧
      ¬ HasEffectivelyLimitWitnessFormat KleeneOCharacteristic :=
  Bridge6.cor15_of_complete Bridge6.complete_O fun n => by
    unfold KleeneOCharacteristic
    split_ifs with h <;> simp [h]

#print axioms Part6.spec_15_O

/-- “Kleene's O has a witness format that is effectively refutable with certainty or verifiable in the limit relative to a suitable oracle.” (B.18(d)) -/
theorem spec_18d_O :
    ∃ x : NatBehaviour,
      HasRelRefutableWitnessFormat x KleeneOCharacteristic ∧
      HasRelLimitWitnessFormat x KleeneOCharacteristic := by
  refine ⟨KleeneOCharacteristic, ?_, ?_⟩
  · exact (Bridge3.relRefutableFormat_iff _ _).2 ((Bridge3.rel_format_refutable_iff _ _).2
      (Describability.Oracle.hyperarithmeticIn_of_recFn (Describability.Hyper.recIn_self _)))
  · exact (Bridge3.relLimitFormat_iff _ _).2 ((Bridge3.rel_format_limit_iff _ _).2
      (Describability.Oracle.hyperarithmeticIn_of_recFn (Describability.Hyper.recIn_self _)))

#print axioms Part6.spec_18d_O

/-- “K is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥ₜ ∅″.” (B.22(d)) -/
theorem spec_22d (x : NatBehaviour) :
    RelVerifiesInLimit x K ↔ HighOracle x :=
  Machine6.limit_K_iff x

#print axioms Part6.spec_22d

/-- “The halting problem is an example of a high oracle.” (B.22(d)) -/
theorem spec_22d_halting : HighOracle (OracleJump EmptyOracle) :=
  Machine6.high_halting

#print axioms Part6.spec_22d_halting

end Part6
