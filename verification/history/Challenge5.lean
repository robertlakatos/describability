import Challenge4b

open MeasureTheory
open scoped ENNReal

/-! Final statements from the second-part feedback. All new declarations are
    namespaced to avoid collisions with earlier modules. -/

namespace Part5

/-- “A fair-coin probability measure exists.” (A.8, B.4) -/
theorem nonempty_IsFairCoinMeasure :
    ∃ μ : Measure Behaviour, IsFairCoinMeasure μ := by
  sorry

/-- “A program is a finite binary string, and a fixed universal machine
imitates every other machine with constant additive overhead.” (A.8, B.3) -/
structure UniversalBinaryPrinter where
  output : BinaryProgram → ℕ → Option Bool
  output_computable : Computable (fun p : BinaryProgram × ℕ => output p.1 p.2)
  translate : BinaryPrinter → BinaryProgram → BinaryProgram
  translate_computable :
    Computable (fun z : BinaryPrinter × BinaryProgram => translate z.1 z.2)
  overhead : BinaryPrinter → ℕ
  overhead_bound : ∀ P p x, PrintsSequence P p x →
    ∃ q, PrintsSequence ⟨output, output_computable⟩ q x ∧
      q.length ≤ p.length + overhead P

/-- “There exists a fixed universal binary printer.” (A.8, B.3) -/
theorem nonempty_UniversalBinaryPrinter :
    Nonempty UniversalBinaryPrinter := by
  sorry

/-- “KC(x) is the length of the shortest program that prints the finite bit
string x on a fixed universal machine.” (B.3) -/
noncomputable def KC (U : UniversalBinaryPrinter) (x : List Bool) : ℕ :=
  sInf {n | ∃ p : BinaryProgram, p.length = n ∧
    ∀ i, i < x.length → U.output p i = some (x[i]!)}

/-- “A formal system enumerates its theorems of the form KC(x)>m, and those
theorems are true.” (A.8, B.3) -/
structure ComplexityFormalSystem (U : UniversalBinaryPrinter) where
  provesGreater : List Bool → ℕ → Prop
  theoremEnumerator : ℕ → Option (List Bool × ℕ)
  enumerator_computable : Computable theoremEnumerator
  enumerates : ∀ x m, provesGreater x m ↔
    ∃ n, theoremEnumerator n = some (x, m)
  sound : ∀ x m, provesGreater x m → m < KC U x

/-- “There exists a formal system of the kind described for Theorem 3.” (B.3) -/
theorem nonempty_ComplexityFormalSystem (U : UniversalBinaryPrinter) :
    Nonempty (ComplexityFormalSystem U) := by
  sorry

/-- “For every formal system F there is a constant c_F such that F proves
KC(x)>c_F for no specific finite sequence x.” (Theorem 3, B.3) -/
theorem spec_3 (U : UniversalBinaryPrinter) (F : ComplexityFormalSystem U) :
    ∃ c : ℕ, ∀ x : List Bool, ¬ F.provesGreater x c := by
  sorry

/-- “In particular, F proves of no observed data ω↾n that producing them
requires a program longer than c_F bits.” (Theorem 3, B.3) -/
theorem spec_3_data (U : UniversalBinaryPrinter) (F : ComplexityFormalSystem U) :
    ∃ c : ℕ, ∀ ω : Behaviour, ∀ n : ℕ,
      ¬ F.provesGreater (boolPrefix ω n) c := by
  sorry

/-- “A program index is interpreted by a computable stage-bounded simulation;
its possibly undefined value is the union of its finite computations.”
(A.8, indices of programs) -/
structure PartialComputableIndexing where
  run : ℕ × ℕ × ℕ → Option ℕ
  run_computable : Computable run
  deterministic : ∀ e n s t a b,
    run (e, n, s) = some a → run (e, n, t) = some b → a = b

/-- “There exists an enumeration of partial computable programs.” (A.8) -/
theorem nonempty_PartialComputableIndexing :
    Nonempty PartialComputableIndexing := by
  sorry

/-- “The partial function φ_e(n) is defined with value v if some finite
simulation stage returns v.” (A.8) -/
def Evaluates (E : PartialComputableIndexing) (e n v : ℕ) : Prop :=
  ∃ s, E.run (e, n, s) = some v

/-- “If φ_e gives 0 or 1 on every input, it computes a binary relation.”
(A.8, indices of programs) -/
def IsTotalBinaryIndex (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  ∀ n, ∃ b : Bool, Evaluates E e n (if b then 1 else 0)

/-- “The relation computed by φ_e is a≤b iff φ_e(⟨a,b⟩)=1.”
(A.8, indices of programs) -/
def IndexRelation (E : PartialComputableIndexing) (e a b : ℕ) : Prop :=
  Evaluates E e (Nat.pair a b) 1

/-- “The field of the ordering consists of the numbers a with a≤a.”
(A.8, indices of programs) -/
def IndexField (E : PartialComputableIndexing) (e : ℕ) : Set ℕ :=
  {a | IndexRelation E e a a}

/-- “The relation can hold only between elements of the field.” (A.8) -/
def IsFieldSupported (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  ∀ a b, IndexRelation E e a b → a ∈ IndexField E e ∧ b ∈ IndexField E e

/-- “The indices whose computed relation is a well-ordering form W.”
(Corollary 15, B.15) -/
def WellOrderingIndex (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  IsTotalBinaryIndex E e ∧ IsFieldSupported E e ∧
    WellFounded (fun a b => IndexRelation E e a b ∧ a ≠ b) ∧
    ∀ a, a ∈ IndexField E e → ∃ b, IndexRelation E e b a ∨ b = a

/-- “W is Π¹₁-complete.” (Corollary 15, B.15) -/
theorem spec_15_W (E : PartialComputableIndexing) :
    Pi11Complete {e : ℕ | WellOrderingIndex E e} := by
  sorry

/-- “The smallest system of notations satisfying the stated closure and
transitivity conditions is Kleene's O.” (A.8, Kleene's O) -/
structure KleeneNotationSystem (E : PartialComputableIndexing) where
  notation : Set ℕ
  less : ℕ → ℕ → Prop
  one : 1 ∈ notation
  successor : ∀ a, a ∈ notation →
    2 ^ a ∈ notation ∧ less a (2 ^ a)
  limit : ∀ e, (∀ n, ∃ a, Evaluates E e n a ∧ a ∈ notation) →
    (∀ n, ∀ a b, Evaluates E e n a → Evaluates E e (n + 1) b →
      less a b) →
      3 * 5 ^ e ∈ notation
  transitive : ∀ a b c, less a b → less b c → less a c

/-- “There exists a system of Kleene notations for the partial computable
enumeration.” (A.8) -/
theorem nonempty_KleeneNotationSystem (E : PartialComputableIndexing) :
    Nonempty (KleeneNotationSystem E) := by
  sorry

/-- “Kleene's O is Π¹₁-complete.” (Corollary 15, B.15) -/
theorem spec_15_O (E : PartialComputableIndexing) :
    Pi11Complete {a : ℕ | ∀ S : KleeneNotationSystem E, a ∈ S.notation} := by
  sorry

/-- “A relative method reads only finite prefixes of the oracle and of the
respondent's sequence.” (B.18(c)) -/
structure RelativeBinaryMethod where
  run : List ℕ × List Bool × ℕ → Option Bool
  run_computable : Computable run
  coherentOracle : ∀ o o' a n b,
    (∃ t, o' = o ++ t) → run (o, a, n) = some b →
      run (o', a, n) = some b
  coherentInput : ∀ o a a' n b,
    (∃ t, a' = a ++ t) → run (o, a, n) = some b →
      run (o, a', n) = some b

/-- “A relative method eventually gives the correct yes/no answer on each
sequence.” (B.18(c)) -/
def RelativeLimitDecides (M : RelativeBinaryMethod) (x : NatBehaviour)
    (H : Set Behaviour) : Prop :=
  ∀ ω, (ω ∈ H ↔ ∃ N, ∀ n, N ≤ n →
    ∃ k, M.run (natPrefix x k, boolPrefix ω k, n) = some true)

/-- “A relative method refutes a singleton with certainty.” (B.18(c)) -/
def RelativeCertainRefuter (M : RelativeBinaryMethod) (x : NatBehaviour)
    (χ : Behaviour) : Prop :=
  ∀ ω, (ω = χ ↔ ∀ n, ∃ k,
    M.run (natPrefix x k, boolPrefix ω k, n) = some false)

/-- “The singleton {χ} is refutable with certainty relative to x exactly if
χ≤_T x.” (B.18(c)) -/
theorem spec_18c_refutable (x : NatBehaviour) (χ : Behaviour) :
    (∃ M : RelativeBinaryMethod, RelativeCertainRefuter M x χ) ↔
      OracleComputableFrom x χ := by
  sorry

/-- “The same condition characterizes when {χ} is verifiable in the limit
relative to x.” (B.18(c)) -/
theorem spec_18c_limit (x : NatBehaviour) (χ : Behaviour) :
    (∃ M : RelativeBinaryMethod, RelativeLimitDecides M x {χ}) ↔
      OracleComputableFrom x χ := by
  sorry

 /-- “Kleene's O is the set of numbers that belong to every notation system
satisfying the defining conditions.” (A.8) -/
noncomputable def KleeneOCharacteristic (E : PartialComputableIndexing) : Behaviour := by
  classical
  exact fun n => decide (∀ S : KleeneNotationSystem E, n ∈ S.notation)

/-- “The characteristic function of Kleene's O is computable from a suitable
oracle.” (B.18(d), recognition of Kleene's O) -/
theorem spec_18d_O (E : PartialComputableIndexing) :
    ∃ x : NatBehaviour,
      OracleComputableFrom x (KleeneOCharacteristic E) := by
  sorry

/-- “There exists a computable randomized judge.” (A.6, B.21) -/
theorem nonempty_ComputableRandomizedMethod :
    ∃ J : RandomizedMethod, ComputableRandomizedMethod J := by
  sorry

/-- “A randomized judge verifies a nonempty hypothesis with no computable
element with reliability p>1/2 only if it has continuum many behaviours.”
(B.21(d)) -/
theorem spec_21d_thm9 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (p : ℝ) (hp : 1 / 2 < p) (J : RandomizedMethod)
    (hcomp : ComputableRandomizedMethod J)
    (hver : VerifiesWithReliability μ J H p) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  sorry

/-- “Such a judge verifies no hypothesis of this kind with fewer than
continuum many elements.” (B.21(d)) -/
theorem spec_21d_cor10 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
      ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p := by
  sorry

/-- “A witness format in which H can be verified in this way exists exactly
when f is hyperarithmetical.” (B.21(d)) -/
theorem spec_21d_thm14 (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → ℕ) :
    HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f := by
  sorry

/-- “A questioning judge is computable when its questions and verdicts are
obtained from finite coin prefixes by computable procedures.” (B.21(e)) -/
def ComputableQuestioningJudge (J : RandomizedQuestioningJudge) : Prop :=
  ∃ qrun : List (ℕ × Bool) × List Bool → Option ℕ,
  ∃ vrun : List (ℕ × Bool) × List Bool → Option Bool,
    Computable qrun ∧ Computable vrun ∧
    (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

/-- “There exists a computable randomized questioning judge.” (B.21(e)) -/
theorem nonempty_ComputableQuestioningJudge :
    ∃ J : RandomizedQuestioningJudge, ComputableQuestioningJudge J := by
  sorry

/-- “There exists a randomized questioning judge.” (B.21(e)) -/
theorem nonempty_RandomizedQuestioningJudge :
    Nonempty RandomizedQuestioningJudge := by
  sorry

/-- “For every randomized questioning judge without respondent memory there
is a passive judge that settles on yes for exactly the same coin sequences.”
(B.21(e)) -/
theorem spec_21e_computable (J : RandomizedQuestioningJudge)
    (hcomp : ComputableQuestioningJudge J) :
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  sorry

/-- “An oracle program is evaluated from finite prefixes of its oracle.”
(A.8, jump) -/
structure OracleProgramEnumeration where
  run : ℕ × List Bool × ℕ → Option Bool
  run_computable : Computable run
  coherent : ∀ e s t k b, (∃ u, t = s ++ u) →
    run (e, s, k) = some b → run (e, t, k) = some b

/-- “There exists an enumeration of oracle programs.” (A.8) -/
theorem nonempty_OracleProgramEnumeration :
    Nonempty OracleProgramEnumeration := by
  sorry

/-- “The jump of x is the set of oracle programs that halt with oracle x.”
(A.8, B.22(d)) -/
def OracleJump (E : OracleProgramEnumeration) (x : NatBehaviour) : NatBehaviour :=
  fun e => if ∃ k, E.run (e, boolPrefix (fun n => x n ≠ 0) k, k) = some true
    then 1 else 0

/-- “The empty oracle is the computable oracle with no positive entries.”
(A.8, B.22(d)) -/
def EmptyOracle : NatBehaviour := fun _ => 0

/-- “An oracle is high when its jump computes the double jump of the empty
oracle.” (B.22(d)) -/
def HighOracle (E : OracleProgramEnumeration) (x : NatBehaviour) : Prop :=
  OracleComputableFrom (OracleJump E x)
    (fun n => decide (OracleJump E (OracleJump E EmptyOracle) n = 1))

/-- “K is verifiable in the limit by a method computable from x exactly if x
is high.” (B.22(d)) -/
theorem spec_22d (E : OracleProgramEnumeration) (x : NatBehaviour) :
    RelVerifiesInLimit x K ↔ HighOracle E x := by
  sorry

/-- “The halting problem is an example of a high oracle.” (B.22(d)) -/
theorem spec_22d_halting (E : OracleProgramEnumeration) :
    HighOracle E (OracleJump E EmptyOracle) := by
  sorry

end Part5
