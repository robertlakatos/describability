import Challenge2

open MeasureTheory
open scoped ENNReal

/-! Missing statements from §§B.3–B.9. The computability and measure-theoretic
    notions below are specified explicitly; proof obligations remain `sorry`. -/

/-- “A program is a finite binary string.” (Appendix A.8) -/
abbrev BinaryProgram := List Bool

/-- “A printer outputs the bits of a sequence when it is given a finite binary program.”
(Appendices A.8 and B.3) -/
structure BinaryPrinter where
  output : BinaryProgram → ℕ → Option Bool
  output_computable : Computable (fun p : BinaryProgram × ℕ => output p.1 p.2)

/-- “A program prints exactly the sequence x.” (Appendices A.8 and B.3) -/
def PrintsSequence (P : BinaryPrinter) (p : BinaryProgram) (x : Behaviour) : Prop :=
  ∀ n, P.output p n = some (x n)

/-- “The fixed universal machine imitates every other machine with a constant
additive overhead in program length.” (Appendix A.8) -/
structure UniversalBinaryPrinter extends BinaryPrinter where
  translates : ∀ P : BinaryPrinter, ∃ compiler : BinaryProgram → BinaryProgram,
    Computable compiler ∧ ∃ c : ℕ, ∀ p,
      (compiler p).length ≤ p.length + c ∧
      ∀ n, output (compiler p) n = P.output p n

/-- “KC(x) > m means that no program of at most m bits prints x.” (Theorem 3, §B.3) -/
def KCExceeds (U : UniversalBinaryPrinter) (x : Behaviour) (m : ℕ) : Prop :=
  ∀ p : BinaryProgram, p.length ≤ m → ¬ PrintsSequence U.toBinaryPrinter p x

/-- “A finite observed string is produced by a program if the program prints
its bits at all positions in the string.” (Theorem 3, §B.3) -/
def PrintsFiniteString (P : BinaryPrinter) (p : BinaryProgram) (s : List Bool) : Prop :=
  ∀ i, i < s.length → P.output p i = some (s.get ⟨i, by omega⟩)

/-- “A finite string requires more than m bits if no program of length at most m
prints it.” (Theorem 3, §B.3) -/
def FiniteKCExceeds (U : UniversalBinaryPrinter) (s : List Bool) (m : ℕ) : Prop :=
  ∀ p : BinaryProgram, p.length ≤ m → ¬ PrintsFiniteString U.toBinaryPrinter p s

/-- “The formal system contains elementary arithmetic and enumerates its theorems
of the form KC(x)>m.” (Appendices A.1 and A.8; Theorem 3, §B.3)
The unspecified elementary base is interpreted as the basic non-induction axioms
of the arithmetic language. -/
inductive ComplexityClaim where
  | sequence : Behaviour → ℕ → ComplexityClaim
  | observed : List Bool → ℕ → ComplexityClaim
  deriving Encodable, DecidableEq, Repr

/-- “A formal system is sound and its theorems of the relevant complexity form are
enumerable by a machine.” (Appendix A.8; Theorem 3, §B.3) -/
structure ComplexityFormalSystem (U : UniversalBinaryPrinter) where
  arithmeticTheory : Set ArithFormula
  containsElementaryArithmetic : ElementaryArithmeticAxioms ⊆ arithmeticTheory
  arithmeticTheoremAt : ℕ → Option ArithFormula
  arithmeticTheoremAt_computable : Computable arithmeticTheoremAt
  arithmeticTheory_enumerated : ∀ φ, φ ∈ arithmeticTheory ↔
    ∃ n, arithmeticTheoremAt n = some φ
  sound_arithmetic : ∀ n φ, arithmeticTheoremAt n = some φ → TrueInNat φ
  theoremAt : ℕ → Option ComplexityClaim
  theoremAt_computable : Computable theoremAt
  sound_sequence : ∀ n x m, theoremAt n = some (.sequence x m) → KCExceeds U x m
  sound_observed : ∀ n s m, theoremAt n = some (.observed s m) →
    FiniteKCExceeds U s m

/-- “F proves the statement KC(x)>m.” (Theorem 3, §B.3) -/
def ProvesKC (U : UniversalBinaryPrinter) (F : ComplexityFormalSystem U)
    (x : Behaviour) (m : ℕ) : Prop :=
  ∃ n, F.theoremAt n = some (.sequence x m)

/-- “F proves that the observed finite data require more than m bits.”
(Theorem 3, §B.3) -/
def ProvesObservedKC (U : UniversalBinaryPrinter) (F : ComplexityFormalSystem U)
    (s : List Bool) (m : ℕ) : Prop :=
  ∃ n, F.theoremAt n = some (.observed s m)

/-- “For every formal system F there is c_F such that F proves KC(x)>c_F for
no specific sequence x.” (Theorem 3, §B.3) -/
theorem spec_3 (U : UniversalBinaryPrinter) (F : ComplexityFormalSystem U) :
    ∃ c_F : ℕ, ∀ x : Behaviour, ¬ ProvesKC U F x c_F := by
  sorry

/-- “In particular, F proves of no observed data ω↾n that producing them requires
a program longer than c_F bits.” (Theorem 3, §B.3) -/
theorem spec_3_data (U : UniversalBinaryPrinter) (F : ComplexityFormalSystem U) :
    ∃ c_F : ℕ,
      (∀ x : Behaviour, ¬ ProvesKC U F x c_F) ∧
      (∀ ω : Behaviour, ∀ n : ℕ,
        ¬ ProvesObservedKC U F (boolPrefix ω n) c_F) := by
  sorry

/-- “A machine using randomness is a Turing functional reading an infinite fair
coin sequence.” (Appendix A.8) -/
structure RandomBinaryMachine where
  run : List Bool × ℕ → Option Bool
  run_computable : Computable run
  coherent : ∀ s t n b, (∃ u, t = s ++ u) →
    run (s, n) = some b → run (t, n) = some b

/-- “The random machine produces x from coin sequence r if every output bit of x
is obtained from some finite coin prefix.” (Appendix A.8) -/
def RandomMachineProduces (Φ : RandomBinaryMachine) (r : Behaviour) (x : Behaviour) : Prop :=
  ∀ n, ∃ k, Φ.run (boolPrefix r k, n) = some (x n)

/-- “The event that a random machine produces x.” (Appendix A.8) -/
def RandomMachineOutputEvent (Φ : RandomBinaryMachine) (x : Behaviour) : Set Behaviour :=
  {r | RandomMachineProduces Φ r x}

/-- “The event that a Turing functional produces a fixed sequence is measurable.”
(Appendix A.8; Theorem 4, §B.4) -/
theorem randomMachineOutputEvent_measurable (Φ : RandomBinaryMachine)
    (x : Behaviour) : MeasurableSet (RandomMachineOutputEvent Φ x) := by
  sorry

/-- “A sequence is produced with positive probability by a machine using randomness.”
(Appendix A.8; Theorem 4, §B.4) -/
def RandomlyProducesWithPositiveProbability (μ : Measure Behaviour)
    (Φ : RandomBinaryMachine) (x : Behaviour) : Prop :=
  0 < μ (RandomMachineOutputEvent Φ x)

/-- “The random machine realizes the ability KK_f on coin sequence r.”
(Theorem 4(c), §B.4) -/
def RandomMachineRealizesAbility (Φ : RandomBinaryMachine)
    (f : ℕ → Bool) (r : Behaviour) : Prop :=
  ∀ n, ∃ k, Φ.run (boolPrefix r k, n) = some (f n)

/-- “The random coin sequences on which the machine realizes KK_f.”
(Theorem 4(c), §B.4) -/
def RandomMachineAbilityEvent (Φ : RandomBinaryMachine) (f : ℕ → Bool) :
    Set Behaviour := {r | RandomMachineRealizesAbility Φ f r}

/-- “The event that a random machine realizes a fixed ability is measurable.”
(Theorem 4(c), §B.4) -/
theorem randomMachineAbilityEvent_measurable (Φ : RandomBinaryMachine)
    (f : ℕ → Bool) : MeasurableSet (RandomMachineAbilityEvent Φ f) := by
  sorry

/-- “A sequence generated by a fair coin is non-computable with probability 1.”
(Theorem 4(a), §B.4) -/
theorem spec_4a (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) :
    μ {r : Behaviour | ¬ Computable r} = 1 := by
  sorry

/-- “If a machine using randomness produces a sequence with positive probability,
that sequence is computable.” (Theorem 4(b), §B.4) -/
theorem spec_4b (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (Φ : RandomBinaryMachine) (x : Behaviour)
    (hpositive : RandomlyProducesWithPositiveProbability μ Φ x) :
    Computable x := by
  sorry

/-- “A sequence is computable exactly if a machine using randomness produces it
with positive probability.” (Converse after Theorem 4(b), §B.4) -/
theorem spec_4b_converse (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (x : Behaviour) :
    Computable x ↔ ∃ Φ : RandomBinaryMachine,
      RandomlyProducesWithPositiveProbability μ Φ x := by
  sorry

/-- “For every non-computable f, KK_f is not verifiable with certainty, and a
machine using randomness realizes KK_f with probability 0.” (Theorem 4(c), §B.4) -/
theorem spec_4c (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (f : ℕ → Bool) (hf : ¬ Computable f) :
    (¬ ∃ M : Method, VerifiesWithCertainty M (KK f)) ∧
    (∀ Φ : RandomBinaryMachine,
      μ {r | RandomMachineRealizesAbility Φ f r} = 0) := by
  sorry

/-- “A law gives the probability of every finite initial segment.” (Appendices A.1 and A.8) -/
abbrev BinaryLaw := List Bool → ℝ

/-- “The law of a biased coin with bias p.” (Theorem 5, §B.5) -/
def CoinBiasLaw (p : ℝ) : BinaryLaw := fun s =>
  p ^ (s.filter id).length * (1 - p) ^ (s.filter (fun b => !b)).length

/-- “A formula of a fixed language singles out exactly one law.” (Theorem 5, §B.5) -/
structure LawDescriptionLanguage where
  wellFormed : ℕ → Prop
  satisfies : ℕ → BinaryLaw → Prop

/-- “A law is describable in L if a finite L-formula singles out exactly that law.”
(Theorem 5, §B.5) -/
def DescribableInLanguage (L : LawDescriptionLanguage) (μ : BinaryLaw) : Prop :=
  ∃ φ : ℕ, L.wellFormed φ ∧ ∀ ν : BinaryLaw, L.satisfies φ ν ↔ ν = μ

/-- “For all but countably many p∈[0,1], the law of the coin with bias p cannot
be described in L.” (Theorem 5, §B.5) -/
theorem spec_5 (L : LawDescriptionLanguage) :
    {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ DescribableInLanguage L (CoinBiasLaw p)}.Countable := by
  sorry

/-- “A probability law assigns nonnegative probabilities to finite cylinders.”
(Appendix A.8; Theorem 6, §B.6) -/
structure ConsistentBinaryLaw where
  cylinder : List Bool → ℝ
  nonnegative : ∀ s, 0 ≤ cylinder s
  empty : cylinder [] = 1
  consistency : ∀ s,
    cylinder s = cylinder (s ++ [false]) + cylinder (s ++ [true])

/-- “A computable law gives each finite-prefix probability as a quotient of two
integers.” (Appendix A.8) -/
def IsComputableBinaryLaw (μ : ConsistentBinaryLaw) : Prop :=
  ∃ q : List Bool → ℚ, Computable q ∧ ∀ s, μ.cylinder s = (q s : ℝ)

/-- “The binary strings of length n.” (Theorem 6, §B.6) -/
def binaryStringsOfLength (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (fun f : Fin n → Bool => List.ofFn f)

/-- “The total variation distance of the first n observations.” (Theorem 6, §B.6) -/
noncomputable def totalVariationPrefix (μ ν : ConsistentBinaryLaw) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s in binaryStringsOfLength n,
    |μ.cylinder s - ν.cylinder s|

/-- “An event about n observations is a set of binary strings of length n.”
(Theorem 6, §B.6) -/
def IsPrefixEvent (n : ℕ) (A : Finset (List Bool)) : Prop :=
  ∀ s ∈ A, s.length = n

/-- “The probability of an event about n observations.” (Theorem 6, §B.6) -/
def PrefixEventProbability (μ : ConsistentBinaryLaw) (A : Finset (List Bool)) : ℝ :=
  ∑ s in A, μ.cylinder s

/-- “For any law μ and n≥1 and ε>0 there is a computable law μ′ whose first-n
distributions have total variation distance at most ε.” (Theorem 6, §B.6) -/
theorem spec_6 (μ : ConsistentBinaryLaw) (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : ConsistentBinaryLaw, IsComputableBinaryLaw ν ∧
      totalVariationPrefix μ ν n ≤ ε := by
  sorry

/-- “For every event A about n observations, |μ(A)-μ′(A)|≤ε.” (Theorem 6, §B.6) -/
theorem spec_6_events (μ ν : ConsistentBinaryLaw) (n : ℕ)
    (ε : ℝ) (A : Finset (List Bool)) (hA : IsPrefixEvent n A)
    (hTV : totalVariationPrefix μ ν n ≤ ε) :
    |PrefixEventProbability μ A - PrefixEventProbability ν A| ≤ ε := by
  sorry

/-- “A binary tree is closed under initial segments.” (Appendix A.5; Lemma 7, §B.7) -/
def IsBinaryTree (T : List Bool → Bool) : Prop :=
  ∀ s b, T (s ++ [b]) = true → T s = true

/-- “The branches of a tree T are the infinite sequences all of whose prefixes
belong to T.” (Appendix A.5; Lemmas 7 and 8, §§B.7–B.8) -/
def TreeBranches (T : List Bool → Bool) : Set Behaviour :=
  {ω | ∀ n, T (boolPrefix ω n) = true}

/-- “A Π⁰₁ class is the set of branches of a computable tree.” (Appendix A.5) -/
def IsPi01Class (C : Set Behaviour) : Prop :=
  ∃ T : List Bool → Bool, Computable T ∧ IsBinaryTree T ∧ C = TreeBranches T

/-- “A family of Π⁰₁ classes is uniformly given by a computable sequence of trees.”
(Lemma 7(a), §B.7) -/
def UniformPi01Union (H : Set Behaviour) : Prop :=
  ∃ T : ℕ × List Bool → Bool,
    Computable T ∧
    (∀ i s b, T (i, s ++ [b]) = true → T (i, s) = true) ∧
    ∀ ω, ω ∈ H ↔ ∃ i, ∀ n, T (i, boolPrefix ω n) = true

/-- “If H is effectively verifiable in the limit, then it is a union of uniformly
indexed Π⁰₁ classes.” (Lemma 7(a), §B.7) -/
theorem spec_7a (H : Set Behaviour) :
    EffectivelyVerifiableInLimit H → UniformPi01Union H := by
  sorry

/-- “If H is effectively refutable with certainty, then H is a Π⁰₁ class.”
(Lemma 7(b), §B.7) -/
theorem spec_7b (H : Set Behaviour) :
    EffectivelyRefutableWithCertainty H → IsPi01Class H := by
  sorry

/-- “An isolated point of a Π⁰₁ class is computable.” (Lemma 8, §B.8) -/
def IsIsolatedBranch (T : List Bool → Bool) (x : Behaviour) : Prop :=
  ∃ n, ∀ y, y ∈ TreeBranches T → boolPrefix y n = boolPrefix x n → y = x

/-- “If x is an isolated point of a Π⁰₁ class, then x is computable.” (Lemma 8, §B.8) -/
theorem spec_8 (T : List Bool → Bool) (hcomp : Computable T)
    (htree : IsBinaryTree T) (x : Behaviour)
    (hbranch : x ∈ TreeBranches T) (hisolated : IsIsolatedBranch T x) :
    Computable x := by
  sorry
