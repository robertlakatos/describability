import Challenge

open MeasureTheory
open scoped ENNReal

/-! Independent specification of the second part of the challenge.
    All theorem proofs are intentionally omitted as requested. -/

/-- “For every non-empty hypothesis H that is verifiable with certainty there is a
computable sequence ω′ such that ω′ ∈ H.” (Theorem 1(a), §B.1) -/
theorem spec_1a (H : Set Behaviour) (hne : H.Nonempty)
    (hverify : ∃ M : Method, VerifiesWithCertainty M H) :
    ∃ ω, Computable ω ∧ ω ∈ H := by
  sorry

/-- “Consequently the property K can be neither verified nor refuted with certainty.”
(Theorem 1(b), §B.1) -/
theorem spec_1b :
    (¬ ∃ M : Method, VerifiesWithCertainty M K) ∧
    (¬ ∃ M : Method, VerifiesWithCertainty M {ω : Behaviour | ω ∉ K}) := by
  sorry

/-! Arithmetic syntax and semantics.  Variables are named by natural numbers;
    quantifiers bind the indicated variable. -/

/-- Terms in the arithmetic language with zero, successor, addition and multiplication.
(Appendices A.1 and B.13) -/
inductive ArithTerm where
  | var : ℕ → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  deriving DecidableEq, Repr, Primcodable

/-- Formulas in the arithmetic language whose logical signs are ¬, ∧ and ∃.
(Appendices A.1 and B.13) -/
inductive ArithFormula where
  | eq : ArithTerm → ArithTerm → ArithFormula
  | neg : ArithFormula → ArithFormula
  | and : ArithFormula → ArithFormula → ArithFormula
  | exists : ℕ → ArithFormula → ArithFormula
  deriving DecidableEq, Repr, Primcodable

/-- “The variables occurring freely in an arithmetic term.” (Appendix B.13) -/
def ArithTerm.freeVars : ArithTerm → Finset ℕ
  | .var x => {x}
  | .zero => ∅
  | .succ t => t.freeVars
  | .add t u => t.freeVars ∪ u.freeVars
  | .mul t u => t.freeVars ∪ u.freeVars

/-- “The variables occurring freely in an arithmetic formula.” (Appendix B.13) -/
def ArithFormula.freeVars : ArithFormula → Finset ℕ
  | .eq t u => t.freeVars ∪ u.freeVars
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists x φ => φ.freeVars.erase x

/-- “A sentence of arithmetic is a formula with no free variables.” (Appendix A.1) -/
def IsArithSentence (φ : ArithFormula) : Prop := φ.freeVars = ∅

/-- “The natural numbers interpret zero, successor, addition and multiplication.”
(Appendix A.1) -/
structure ArithStructure where
  Carrier : Type
  zero : Carrier
  succ : Carrier → Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier

/-- Interpretation of arithmetic terms in an arithmetic structure. (Appendix A.1) -/
def ArithTerm.eval (M : ArithStructure) (ρ : ℕ → M.Carrier) : ArithTerm → M.Carrier
  | .var x => ρ x
  | .zero => M.zero
  | .succ t => M.succ (t.eval M ρ)
  | .add t u => M.add (t.eval M ρ) (u.eval M ρ)
  | .mul t u => M.mul (t.eval M ρ) (u.eval M ρ)

/-- Satisfaction of arithmetic formulas in an arithmetic structure. (Appendix A.1) -/
def ArithFormula.Holds (M : ArithStructure) (ρ : ℕ → M.Carrier) :
    ArithFormula → Prop
  | .eq t u => t.eval M ρ = u.eval M ρ
  | .neg φ => ¬ φ.Holds M ρ
  | .and φ ψ => φ.Holds M ρ ∧ ψ.Holds M ρ
  | .exists x φ => ∃ a, φ.Holds M (Function.update ρ x a)

/-- The standard arithmetic structure on ℕ. (Appendix A.1) -/
def standardArithmetic : ArithStructure where
  Carrier := ℕ
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul

/-- “Truth in the natural numbers” for arithmetic sentences. (Appendix A.1) -/
def TrueInNat (φ : ArithFormula) : Prop :=
  φ.Holds standardArithmetic (fun _ => 0)

/-- “The truth set of arithmetic sentences.” (Appendix A.1) -/
def ArithmeticTruth : Set ArithFormula := {φ | IsArithSentence φ ∧ TrueInNat φ}

/-- Substitution of a term for the free occurrences of a variable in a term. (Appendix B.13) -/
def ArithTerm.subst (x : ℕ) (r : ArithTerm) : ArithTerm → ArithTerm
  | .var y => if y = x then r else .var y
  | .zero => .zero
  | .succ t => .succ (t.subst x r)
  | .add t u => .add (t.subst x r) (u.subst x r)
  | .mul t u => .mul (t.subst x r) (u.subst x r)

/-- Substitution of a term for the free occurrences of a variable in a formula.
(Appendix B.13) -/
def ArithFormula.subst (x : ℕ) (r : ArithTerm) : ArithFormula → ArithFormula
  | .eq t u => .eq (t.subst x r) (u.subst x r)
  | .neg φ => .neg (φ.subst x r)
  | .and φ ψ => .and (φ.subst x r) (ψ.subst x r)
  | .exists y φ => if y = x then .exists y φ else .exists y (φ.subst x r)

/-- The numeral denoting a natural number in arithmetic. (Appendix B.13) -/
def arithNumeral : ℕ → ArithTerm
  | 0 => .zero
  | n + 1 => .succ (arithNumeral n)

/-- The formula ∀x φ, represented using the language's signs ¬ and ∃. (Appendix A.1) -/
def arithForall (x : ℕ) (φ : ArithFormula) : ArithFormula :=
  .neg (.exists x (.neg φ))

/-- The formula φ → ψ, represented using the language's signs ¬ and ∧. (Appendix A.1) -/
def arithImp (φ ψ : ArithFormula) : ArithFormula := .neg (.and φ (.neg ψ))

/-- Universal closure of a formula over its finitely many free variables. (Appendix A.1) -/
def closeArithFormula (φ : ArithFormula) : ArithFormula :=
  φ.freeVars.toList.foldr arithForall φ

/-- The induction axiom instance for φ and variable x. (Peano arithmetic, Appendix B.12) -/
def arithInductionAxiom (φ : ArithFormula) (x : ℕ) : ArithFormula :=
  closeArithFormula
    (arithImp
      (.and (φ.subst x .zero)
        (arithForall x (arithImp φ (φ.subst x (.succ (.var x))))))
      (arithForall x φ))

/-- “Peano arithmetic” as its usual zero, successor, addition, multiplication and
induction axiom schemes in the stated arithmetic language. (Appendix B.12) -/
def PA : Set ArithFormula := {φ |
  (∃ x, φ = closeArithFormula (arithForall x
    (.neg (.eq (.succ (.var x)) .zero)))) ∨
  (∃ x y, φ = closeArithFormula (arithForall x (arithForall y
    (arithImp (.eq (.succ (.var x)) (.succ (.var y)))
      (.eq (.var x) (.var y)))))) ∨
  (∃ x, φ = closeArithFormula (arithForall x
    (.eq (.add (.var x) .zero) (.var x)))) ∨
  (∃ x y, φ = closeArithFormula (arithForall x (arithForall y
    (.eq (.add (.var x) (.succ (.var y)))
      (.succ (.add (.var x) (.var y))))))) ∨
  (∃ x, φ = closeArithFormula (arithForall x
    (.eq (.mul (.var x) .zero) .zero))) ∨
  (∃ x y, φ = closeArithFormula (arithForall x (arithForall y
    (.eq (.mul (.var x) (.succ (.var y)))
      (.add (.mul (.var x) (.var y)) (.var x)))))) ∨
  (∃ ψ x, φ = arithInductionAxiom ψ x) }

/-- A structure satisfies a closed arithmetic theory. (Appendix B.12) -/
def ModelsArithTheory (M : ArithStructure) (T : Set ArithFormula) : Prop :=
  ∀ φ, φ ∈ T → IsArithSentence φ → φ.Holds M (fun _ => M.zero)

/-- A structure is a model of the Peano axioms just specified. (Appendix B.12) -/
def ModelsPA (M : ArithStructure) : Prop :=
  ∀ φ, φ ∈ PA → φ.Holds M (fun _ => M.zero)

/-- A complete, semantically consistent extension of PA. Consistency is expressed
as existence of a structure satisfying both PA and the theory. (Appendix B.12) -/
def CompleteConsistentExtensionPA (T : Set ArithFormula) : Prop :=
  PA ⊆ T ∧
  (∀ φ, IsArithSentence φ → φ ∈ T ∨ .neg φ ∈ T) ∧
  (∃ M, ModelsPA M ∧ ModelsArithTheory M T)

/-- Quantifier-free arithmetic formulas. (Appendix B.15) -/
inductive IsQuantifierFree : ArithFormula → Prop
  | eq (t u : ArithTerm) : IsQuantifierFree (.eq t u)
  | neg {φ} : IsQuantifierFree φ → IsQuantifierFree (.neg φ)
  | and {φ ψ} : IsQuantifierFree φ → IsQuantifierFree ψ → IsQuantifierFree (.and φ ψ)

/-- “A Π₁ sentence has a universal prefix and a quantifier-free matrix.” (Appendix A.1) -/
inductive IsPiOneFormula : ArithFormula → Prop
  | matrix {φ} : IsQuantifierFree φ → IsPiOneFormula φ
  | forall {x φ} : IsPiOneFormula φ →
      IsPiOneFormula (.neg (.exists x (.neg φ)))

/-- The fixed computable, repetition-free enumerations of arithmetic and Π₁ sentences.
(Appendix A.1) -/
structure ArithmeticEnumeration where
  sentence : ℕ → ArithFormula
  sentence_computable : Computable sentence
  sentence_injective : Function.Injective sentence
  sentence_complete : ∀ φ, IsArithSentence φ → ∃ n, sentence n = φ
  piOne : ℕ → ArithFormula
  piOne_computable : Computable piOne
  piOne_injective : Function.Injective piOne
  piOne_is_sentence : ∀ n, IsArithSentence (piOne n)
  piOne_is_piOne : ∀ n, IsPiOneFormula (piOne n)
  piOne_complete : ∀ φ, IsArithSentence φ → IsPiOneFormula φ → ∃ n, piOne n = φ

/-- “The indices of true Π₁ sentences.” (Lemma 11, §B.11) -/
def TruePiOneIndices (E : ArithmeticEnumeration) : Set ℕ :=
  {n | TrueInNat (E.piOne n)}

/-- An enumerable subset of ℕ, given by a computable partial enumeration. (Lemma 11, §B.11) -/
def EnumerableSet (S : Set ℕ) : Prop :=
  ∃ e : ℕ → Option ℕ, Computable e ∧
    ∀ n, n ∈ S ↔ ∃ k, e k = some n

/-- A decidable subset of ℕ, given by a computable characteristic function. (Lemma 11, §B.11) -/
def DecidableSet (S : Set ℕ) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ n, d n = (if n ∈ S then true else false)

/-- “The set of indices of true Π₁ sentences is not decidable, but its complement is
enumerable.” (Lemma 11, §B.11) -/
theorem spec_11 (E : ArithmeticEnumeration) :
    ¬ DecidableSet (TruePiOneIndices E) ∧
      EnumerableSet (TruePiOneIndices E)ᶜ := by
  sorry

/-- The four testability predicates used in Table 4. (Appendix A.3, §B.12) -/
def EffectivelyRefutableInLimit (H : Set Behaviour) : Prop :=
  EffectivelyVerifiableInLimit Hᶜ

/-- A hypothesis excludes every machine exactly when it contains no computable behaviour.
(Theorem 9 and Table 4, §B.12) -/
def ExcludesEveryMachine (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H → ¬ Computable ω

/-- H1: “For every n, if ω(n)=1, then ψₙ is true.” (§B.12) -/
def H1 (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | ∀ n, ω n = true → TrueInNat (E.piOne n)}

/-- H2: “For every n, if ψₙ is true, then ω(n)=1.” (§B.12) -/
def H2 (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | ∀ n, TrueInNat (E.piOne n) → ω n = true}

/-- H3: “H1 ∩ H2 = {χ_T}.” (§B.12) -/
def H3 (E : ArithmeticEnumeration) : Set Behaviour := H1 E ∩ H2 E

/-- The theory asserted by a behaviour in the full sentence enumeration. (§B.12) -/
def AssertedTheory (E : ArithmeticEnumeration) (ω : Behaviour) : Set ArithFormula :=
  {φ | ∃ n, ω n = true ∧ E.sentence n = φ}

/-- H4: “The set {σₙ : ω(n)=1} is a complete, consistent extension of PA.” (§B.12) -/
def H4 (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | CompleteConsistentExtensionPA (AssertedTheory E ω)}

/-- “H1: excludes no machine; refutable with certainty; refutable in the limit;
and verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H1 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H1 E) ∧
    EffectivelyRefutableWithCertainty (H1 E) ∧
    EffectivelyRefutableInLimit (H1 E) ∧
    EffectivelyVerifiableInLimit (H1 E) := by
  sorry

/-- “H2: excludes no machine; is not refutable with certainty; is refutable in the
limit; and is not verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H2 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H2 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H2 E) ∧
    EffectivelyRefutableInLimit (H2 E) ∧
    ¬ EffectivelyVerifiableInLimit (H2 E) := by
  sorry

/-- “H3: excludes every machine; is not refutable with certainty; is refutable in the
limit; and is not verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H3 (E : ArithmeticEnumeration) :
    ExcludesEveryMachine (H3 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H3 E) ∧
    EffectivelyRefutableInLimit (H3 E) ∧
    ¬ EffectivelyVerifiableInLimit (H3 E) := by
  sorry

/-- “H4: excludes every machine and is both refutable with certainty and refutable
and verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H4 (E : ArithmeticEnumeration) :
    ExcludesEveryMachine (H4 E) ∧
    EffectivelyRefutableWithCertainty (H4 E) ∧
    EffectivelyRefutableInLimit (H4 E) ∧
    EffectivelyVerifiableInLimit (H4 E) := by
  sorry

/-- “H4 is not empty.” (Proposition 12, §B.12) -/
theorem spec_12_nonempty (E : ArithmeticEnumeration) : (H4 E).Nonempty := by
  sorry

