import Challenge6

open MeasureTheory
open scoped ENNReal
open Classical

namespace Part6

/-- “W is Π¹₁-complete, is not Σ¹₁ or hyperarithmetical, and has no witness format effectively refutable with certainty or verifiable in the limit.” (Corollary 15, B.15) -/
theorem spec_15_W :
    Pi11Complete W ∧ ¬ Sigma11Definable W ∧ ¬ Delta11Definable W ∧
      ¬ Hyperarithmetical (fun n => if n ∈ W then 1 else 0) ∧
      ¬ HasEffectivelyRefutableWitnessFormat (fun n => if n ∈ W then 1 else 0) ∧
      ¬ HasEffectivelyLimitWitnessFormat (fun n => if n ∈ W then 1 else 0) := by
  sorry

/-- “Kleene's O is Π¹₁-complete, is not Σ¹₁ or hyperarithmetical, and has no witness format effectively refutable with certainty or verifiable in the limit.” (Corollary 15, B.15) -/
theorem spec_15_O :
    Pi11Complete KleeneO ∧ ¬ Sigma11Definable KleeneO ∧ ¬ Delta11Definable KleeneO ∧
      ¬ Hyperarithmetical KleeneOCharacteristic ∧
      ¬ HasEffectivelyRefutableWitnessFormat KleeneOCharacteristic ∧
      ¬ HasEffectivelyLimitWitnessFormat KleeneOCharacteristic := by
  sorry

/-- “With yes–no answers the hypothesis {χ} is refutable with certainty relative to x exactly if χ≤_T x.” (B.18(c)) -/
theorem spec_18c_refutable (x : NatBehaviour) (χ : Behaviour) :
    RelRefutesWithCertainty x {χ} ↔ OracleComputableFrom x χ := by
  sorry

/-- “The same condition characterizes when {χ} is verifiable in the limit relative to x.” (B.18(c)) -/
theorem spec_18c_limit (x : NatBehaviour) (χ : Behaviour) :
    RelVerifiesInLimit x {χ} ↔ OracleComputableFrom x χ := by
  sorry

/-- “Kleene's O has a witness format that is effectively refutable with certainty or verifiable in the limit relative to a suitable oracle.” (B.18(d)) -/
theorem spec_18d_O :
    ∃ x : NatBehaviour,
      HasRelRefutableWitnessFormat x KleeneOCharacteristic ∧
      HasRelLimitWitnessFormat x KleeneOCharacteristic := by
  sorry

/-- “A computable randomized questioning judge computes its questions and verdicts from coherent finite prefixes of the coin sequence.” (B.21(e)) -/
def ComputableRandomizedQuestioningJudge (J : RandomizedQuestioningJudge) : Prop :=
  ∃ qrun : List (ℕ × Bool) × List Bool → Option ℕ,
  ∃ vrun : List (ℕ × Bool) × List Bool → Option Bool,
    Computable qrun ∧ Computable vrun ∧
    (∀ s u v q, (∃ w, v = u ++ w) → qrun (s, u) = some q →
      qrun (s, v) = some q) ∧
    (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b →
      vrun (s, v) = some b) ∧
    (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

/-- “For every computable randomized questioning judge there is a computable passive judge that settles on yes for exactly the same sequences of tosses.” (B.21(e)) -/
theorem spec_21e_computable (J : RandomizedQuestioningJudge)
    (hcomp : ComputableRandomizedQuestioningJudge J) :
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  sorry

/-- “An oracle program is an index for a finite-prefix procedure that may halt after reading finitely many values of its oracle.” (A.8, jump) -/
def runOracleProgramFuel (e : ℕ) (oraclePrefix : List ℕ) (fuel : ℕ) : Option Bool :=
  let oracle := fun i : ℕ => oraclePrefix[i]?
  (runRegisterMachineFuel oracle fuel (registerProgramAt e)
    (initialRegisterMachineState [] 0)).map (fun state => decide (state.registers 0 ≠ 0))

/-- “The program e halts relative to oracle x if some finite oracle prefix lets it halt.” (A.8, jump) -/
def OracleProgramHalts (x : NatBehaviour) (e : ℕ) : Prop :=
  ∃ n fuel b, runOracleProgramFuel e (natPrefix x n) fuel = some b

/-- “The jump x′ is the set of programs that halt given oracle x.” (A.8, jump) -/
noncomputable def OracleJump (x : NatBehaviour) : NatBehaviour :=
  fun e => if OracleProgramHalts x e then 1 else 0

/-- “The empty oracle ∅ is the constantly zero sequence.” (A.8, B.22(d)) -/
def EmptyOracle : NatBehaviour := fun _ => 0

/-- “An oracle is high when its jump computes the double jump of the empty oracle, that is, x′ ≥ₜ ∅″.” (B.22(d)) -/
def HighOracle (x : NatBehaviour) : Prop :=
  OracleComputableFrom (OracleJump x) (OracleJump (OracleJump EmptyOracle))

/-- “K is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥ₜ ∅″.” (B.22(d)) -/
theorem spec_22d (x : NatBehaviour) :
    RelVerifiesInLimit x K ↔ HighOracle x := by
  sorry

/-- “The halting problem is an example of a high oracle.” (B.22(d)) -/
theorem spec_22d_halting : HighOracle (OracleJump EmptyOracle) := by
  sorry

end Part6