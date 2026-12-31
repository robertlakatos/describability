import Bridge6
import Bridge6a

/-! The definitions of `Challenge6b.lean`, copied word for word. One of them,
`ComputableRandomizedQuestioningJudge`, is in `Bridge6a.lean`. -/

open MeasureTheory
open scoped ENNReal
open Classical

namespace Part6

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

end Part6
