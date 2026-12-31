import Bridge6Jump
import NonVacuity6

/-!
# The notions of `Challenge6b.lean` are not empty

For the notions of the jump: programs that halt and programs that do not, both values of the jump, an oracle that is
high and one that is not. For `ComputableRandomizedQuestioningJudge` see `NonVacuity6a.lean`.
-/

open Describability
open Part6

namespace NonVacuity6b

/-- The program that reads the oracle at 0 needs one value of it. -/
theorem run_examples : runOracleProgramFuel (Encodable.encode ([.readOracle 0 0 1, .halt] : RegisterProgram)) [] 2 = none ∧
    runOracleProgramFuel (Encodable.encode ([.readOracle 0 0 1, .halt] : RegisterProgram)) [7] 2 = some true := by
  constructor <;> (rw [runOracleProgramFuel, Machine6.programAt_encode]; rfl)

#print axioms NonVacuity6b.run_examples

/-- With every oracle some program halts and some other one does not. -/
theorem halts_examples (x : NatBehaviour) : (∃ e, OracleProgramHalts x e) ∧ ∃ e, ¬ OracleProgramHalts x e := by
  constructor
  · refine ⟨Encodable.encode ([.halt] : RegisterProgram), 0, 1, false, ?_⟩
    rw [runOracleProgramFuel, Machine6.programAt_encode]
    rfl
  · refine ⟨Encodable.encode ([] : RegisterProgram), ?_⟩
    rintro ⟨n, f, b, h⟩
    rw [runOracleProgramFuel, Machine6.programAt_encode] at h
    cases f <;> simp [runRegisterMachineFuel] at h

#print axioms NonVacuity6b.halts_examples

/-- The jump has both values. -/
theorem jump_examples (x : NatBehaviour) : (∃ e, OracleJump x e = 1) ∧ ∃ e, OracleJump x e = 0 := by
  classical
  obtain ⟨⟨e, he⟩, e', he'⟩ := halts_examples x
  exact ⟨⟨e, by simp [OracleJump, he]⟩, e', by simp [OracleJump, he']⟩

#print axioms NonVacuity6b.jump_examples

/-- The halting problem is high, the empty oracle is not. -/
theorem high_examples : Part6.HighOracle (OracleJump EmptyOracle) ∧ ¬ Part6.HighOracle EmptyOracle :=
  ⟨Machine6.high_halting, fun h =>
    HighOracle.not_high_of_computable (Computable.const 0) ((Machine6.highOracle_iff _).1 h)⟩

#print axioms NonVacuity6b.high_examples

end NonVacuity6b
