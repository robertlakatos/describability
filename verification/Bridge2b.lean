import Bridge2

/-! The definitions of `Challenge2b.lean`, copied word for word; the statements are proved in
`Solution2b.lean`. That the copy agrees with the specification is checked by Comparator. -/

open MeasureTheory
open scoped ENNReal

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
  (1 / 2 : ℝ) * ∑ s ∈ binaryStringsOfLength n,
    |μ.cylinder s - ν.cylinder s|

/-- “An event about n observations is a set of binary strings of length n.”
(Theorem 6, §B.6) -/
def IsPrefixEvent (n : ℕ) (A : Finset (List Bool)) : Prop :=
  ∀ s ∈ A, s.length = n

/-- “The probability of an event about n observations.” (Theorem 6, §B.6) -/
def PrefixEventProbability (μ : ConsistentBinaryLaw) (A : Finset (List Bool)) : ℝ :=
  ∑ s ∈ A, μ.cylinder s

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

/-- “An isolated point of a Π⁰₁ class is computable.” (Lemma 8, §B.8) -/
def IsIsolatedBranch (T : List Bool → Bool) (x : Behaviour) : Prop :=
  ∃ n, ∀ y, y ∈ TreeBranches T → boolPrefix y n = boolPrefix x n → y = x
