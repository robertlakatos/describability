import Bridge2b
import Bridge4b

/-! The definitions of `Challenge6.lean` that do not depend on a theorem of that file, copied word for word but for two
technical points, without which the interpreter does not compile: each `{state with …}` stands on one line, and the
removed `program.get? state.pc` is written `program[state.pc]?`. -/

open MeasureTheory
open scoped ENNReal
open Classical

-- The derived `Encodable` instance contains private definitions, and a private name includes the name of its module.
-- Comparator compares the definitions by name, so this one type is declared under the module name of the specification.
open Lean in run_cmd modifyEnv (·.setMainModule `Challenge6)

namespace Part6

/-- “A register-machine instruction is one step of a finite program.” (Appendix A.8; fixed machine coding) -/
inductive RegisterInstruction where
  | halt
  | jump (target : ℕ)
  | increment (register target : ℕ)
  | decrementJump (register zeroTarget positiveTarget : ℕ)
  | readInput (indexRegister targetRegister target : ℕ)
  | emitConstant (bit : Bool) (target : ℕ)
  | emitRegister (register target : ℕ)
  | readOracle (indexRegister targetRegister target : ℕ)
  deriving DecidableEq, Encodable

-- From here on the module has its own name again.
open Lean in run_cmd modifyEnv (·.setMainModule `Bridge6)

/-- “A program is a finite sequence of machine instructions.” (Appendix A.8; fixed register-machine coding) -/
abbrev RegisterProgram := List RegisterInstruction

/-- “A machine configuration records its instruction position, registers, input and output.” (Appendix A.8) -/
structure RegisterMachineState where
  pc : ℕ
  registers : ℕ → ℕ
  input : BinaryProgram
  output : BinaryProgram

/-- “Updating one register leaves all other registers unchanged.” (Appendix A.8) -/
def updateRegister (r : ℕ → ℕ) (i v : ℕ) : ℕ → ℕ :=
  fun j => if j = i then v else r j

/-- “A machine starts at its first instruction with the input in register zero and all other registers zero.” (Appendix A.8) -/
def initialRegisterMachineState (input : BinaryProgram) (n : ℕ) : RegisterMachineState where
  pc := 0
  registers := fun i => if i = 0 then n else 0
  input := input
  output := []

/-- “The finite-step interpreter executes a program for at most the specified number of steps.” (Appendix A.8; fixed universal machine) -/
def runRegisterMachineFuel (oracle : ℕ → Option ℕ) :
    ℕ → RegisterProgram → RegisterMachineState → Option RegisterMachineState
  | 0, _, _ => none
  | fuel + 1, program, state =>
      match program[state.pc]? with
      | none => none
      | some .halt => some state
      | some (.jump target) =>
          runRegisterMachineFuel oracle fuel program {state with pc := target}
      | some (.increment register target) =>
          runRegisterMachineFuel oracle fuel program
            {state with pc := target, registers := updateRegister state.registers register (state.registers register + 1)}
      | some (.decrementJump register zeroTarget positiveTarget) =>
          if state.registers register = 0 then
            runRegisterMachineFuel oracle fuel program {state with pc := zeroTarget}
          else
            runRegisterMachineFuel oracle fuel program
              {state with pc := positiveTarget, registers := updateRegister state.registers register (state.registers register - 1)}
      | some (.readInput indexRegister targetRegister target) =>
          let bit := state.input.getD (state.registers indexRegister) false
          runRegisterMachineFuel oracle fuel program
            {state with pc := target, registers := updateRegister state.registers targetRegister (if bit then 1 else 0)}
      | some (.emitConstant bit target) =>
          runRegisterMachineFuel oracle fuel program
            {state with pc := target, output := state.output ++ [bit]}
      | some (.emitRegister register target) =>
          runRegisterMachineFuel oracle fuel program
            {state with pc := target, output := state.output ++ [decide (state.registers register ≠ 0)]}
      | some (.readOracle indexRegister targetRegister target) =>
          match oracle (state.registers indexRegister) with
          | none => none
          | some value =>
              runRegisterMachineFuel oracle fuel program
                {state with pc := target, registers := updateRegister state.registers targetRegister value}

/-- “A natural-number program is decoded from its Gödel number.” (Appendix A.8; usual program enumeration) -/
def registerProgramAt (e : ℕ) : RegisterProgram :=
  (Encodable.decode e).getD []

/-- “The partial value φₑ(n) is defined with value v if the indexed program halts with register-zero value v.” (Appendix A.8) -/
def PhiComputes (e n v : ℕ) : Prop :=
  ∃ fuel, ∃ state,
    runRegisterMachineFuel (fun _ => some 0) fuel (registerProgramAt e)
      (initialRegisterMachineState [] n) = some state ∧ state.registers 0 = v

/-- “The fixed universal machine decodes a machine description followed by its finite binary input.” (Appendix A.8; universal interpreter) -/
def decodeUniversalBinaryProgram (p : BinaryProgram) : RegisterProgram × BinaryProgram :=
  let header := p.takeWhile id
  (registerProgramAt header.length, p.drop (header.length + 1))

/-- “The universal program consists of a unary Gödel code for the simulated machine followed by its input.” (Appendix A.8) -/
def encodeUniversalBinaryProgram (P : RegisterProgram) (input : BinaryProgram) : BinaryProgram :=
  List.replicate (Encodable.encode P) true ++ [false] ++ input

/-- “The fixed universal machine executes the decoded machine on the encoded input.” (Appendix A.8) -/
def universalBinaryMachine (p : BinaryProgram) (fuel : ℕ) : Option BinaryProgram :=
  let (program, input) := decodeUniversalBinaryProgram p
  (runRegisterMachineFuel (fun _ => some 0) fuel program
    (initialRegisterMachineState input 0)).map RegisterMachineState.output

/-- “The finite string x is printed by p if the fixed universal machine halts with output x.” (B.3) -/
def UniversalMachinePrints (p : BinaryProgram) (x : List Bool) : Prop :=
  ∃ fuel, universalBinaryMachine p fuel = some x

/-- “The field of the ordering consists of the numbers a with a≤a.” (A.8, indices of programs) -/
def ComputedRelation (e a b : ℕ) : Prop :=
  PhiComputes e (Nat.pair a b) 1

/-- “If φₑ gives 0 or 1 on every input, it computes a binary relation.” (A.8, indices of programs) -/
def IsTotalBinaryIndex (e : ℕ) : Prop :=
  ∀ n, PhiComputes e n 0 ∨ PhiComputes e n 1

/-- “The field of the ordering consists of the numbers a with a≤a.” (A.8, indices of programs) -/
def ComputedField (e : ℕ) : Set ℕ :=
  {a | ComputedRelation e a a}

/-- “The relation can hold only between elements of the field.” (A.8, indices of programs) -/
def RelationIsFieldSupported (e : ℕ) : Prop :=
  ∀ a b, ComputedRelation e a b → a ∈ ComputedField e ∧ b ∈ ComputedField e

/-- “The relation computed by φₑ is a well-ordering of its field.” (Corollary 15, B.15) -/
def IsComputedWellOrdering (e : ℕ) : Prop :=
  IsTotalBinaryIndex e ∧ RelationIsFieldSupported e ∧
  (∀ a b, a ∈ ComputedField e → b ∈ ComputedField e →
    ComputedRelation e a b ∨ ComputedRelation e b a) ∧
  (∀ a b, a ∈ ComputedField e → b ∈ ComputedField e →
    ComputedRelation e a b → ComputedRelation e b a → a = b) ∧
  (∀ a b c, a ∈ ComputedField e → b ∈ ComputedField e → c ∈ ComputedField e →
    ComputedRelation e a b → ComputedRelation e b c → ComputedRelation e a c) ∧
  (∀ s : Set ℕ, s.Nonempty → s ⊆ ComputedField e →
    ∃ a, a ∈ s ∧ ∀ b, b ∈ s → ComputedRelation e a b)

/-- “W is the set of indices e for which the binary relation computed by φₑ is a well-ordering.” (Corollary 15, B.15) -/
def W : Set ℕ := {e | IsComputedWellOrdering e}

/-- “The number 1 belongs to every system of Kleene notations.” (A.8, Kleene's O) -/
structure KleeneNotationSystem where
  carrier : Set ℕ
  less : ℕ → ℕ → Prop
  one : 1 ∈ carrier
  successor : ∀ a, a ∈ carrier → 2 ^ a ∈ carrier ∧ less a (2 ^ a)
  limit : ∀ e,
    (∀ n, ∃ a, PhiComputes e n a ∧ a ∈ carrier) →
    (∀ n a b, PhiComputes e n a → PhiComputes e (n + 1) b → less a b) →
    3 * 5 ^ e ∈ carrier ∧
      ∀ n a, PhiComputes e n a → less a (3 * 5 ^ e)
  transitive : ∀ a b c, less a b → less b c → less a c

/-- “There is at least one system satisfying the stated closure and transitivity conditions.” (A.8, Kleene's O; a trivial ambient system) -/
def universalKleeneNotationSystem : KleeneNotationSystem where
  carrier := Set.univ
  less := fun _ _ => True
  one := by simp
  successor := by
    intro a ha
    exact ⟨by simp, trivial⟩
  limit := by
    intro e hvalues hsteps
    exact ⟨by simp, by intro n a ha; trivial⟩
  transitive := by
    intro a b c hab hbc
    trivial

/-- “The smallest system of notations satisfying the closure and transitivity conditions is Kleene's O.” (A.8, Kleene's O) -/
noncomputable def KleeneO : Set ℕ :=
  {a | ∀ S : KleeneNotationSystem, a ∈ S.carrier}

/-- “The relation a <_O b is the common transitive notation relation.” (A.8, Kleene's O) -/
noncomputable def KleeneOLess (a b : ℕ) : Prop :=
  ∀ S : KleeneNotationSystem, S.less a b

/-- “Kleene's O is the smallest system of notations satisfying the stated closure and transitivity conditions.” (A.8, Kleene's O) -/
noncomputable def KleeneOSystem : KleeneNotationSystem where
  carrier := KleeneO
  less := KleeneOLess
  one := by
    intro S
    exact S.one
  successor := by
    intro a ha
    constructor
    · intro S
      exact (S.successor a (ha S)).1
    · intro S
      exact (S.successor a (ha S)).2
  limit := by
    intro e hvalues hsteps
    constructor
    · intro S
      exact (S.limit e
        (by
          intro n
          obtain ⟨a, hEval, ha⟩ := hvalues n
          exact ⟨a, hEval, ha S⟩)
        (by
          intro n a b ha hb
          exact hsteps n a b ha hb S)).1
    · intro n a ha S
      exact (S.limit e
        (by
          intro m
          obtain ⟨b, hEval, hb⟩ := hvalues m
          exact ⟨b, hEval, hb S⟩)
        (by
          intro m a b ha hb
          exact hsteps m a b ha hb S)).2 n a ha
  transitive := by
    intro a b c hab hbc S
    exact S.transitive a b c (hab S) (hbc S)

/-- “The characteristic function of Kleene's O gives 1 on its notations and 0 elsewhere.” (B.15, B.18(d)) -/
noncomputable def KleeneOCharacteristic : ℕ → ℕ :=
  fun n => if n ∈ KleeneO then 1 else 0

/-- “A function has an effectively verifiable-in-the-limit witness format when some witness set is effectively verifiable in the limit.” (B.15) -/
def HasEffectivelyLimitWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ M : NatMethod, Computable M ∧
      ∀ y, y ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (natPrefix y n) = true

end Part6
