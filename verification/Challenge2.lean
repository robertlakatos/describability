import Challenge

open MeasureTheory
open scoped ENNReal

/-! Independent specification of the second part, corrected after feedback round 1.
    Theorem proofs are intentionally omitted as required. -/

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
    (¬ ∃ M : Method, VerifiesWithCertainty M Kᶜ) := by
  sorry

/-! Arithmetic syntax. The variable-binding convention is named variables indexed by ℕ.
    The language has exactly the arithmetic signs listed in Appendix A.8; the logical
    signs ¬, ∧ and ∃ are those fixed in Appendix A.1. -/

/-- “The arithmetic terms use 0, successor, addition and multiplication.” (Appendix A.8) -/
inductive ArithTerm where
  | var : ℕ → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  deriving DecidableEq, Repr, Encodable

/-- “Arithmetic formulas use equality, order, negation, conjunction and existential
quantification.” (Appendices A.1 and A.8) -/
inductive ArithFormula where
  | eq : ArithTerm → ArithTerm → ArithFormula
  | lt : ArithTerm → ArithTerm → ArithFormula
  | neg : ArithFormula → ArithFormula
  | and : ArithFormula → ArithFormula → ArithFormula
  | exists : ℕ → ArithFormula → ArithFormula
  deriving DecidableEq, Repr, Encodable

/-- “The free variables of a term.” (Appendix A.8) -/
def ArithTerm.freeVars : ArithTerm → Finset ℕ
  | .var x => {x}
  | .zero => ∅
  | .succ t => t.freeVars
  | .add t u => t.freeVars ∪ u.freeVars
  | .mul t u => t.freeVars ∪ u.freeVars

/-- “The free variables of a formula.” (Appendix A.8) -/
def ArithFormula.freeVars : ArithFormula → Finset ℕ
  | .eq t u => t.freeVars ∪ u.freeVars
  | .lt t u => t.freeVars ∪ u.freeVars
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists x φ => φ.freeVars.erase x

/-- “A sentence of arithmetic is a formula with no free variables.” (Appendix A.1) -/
def IsArithSentence (φ : ArithFormula) : Prop := φ.freeVars = ∅

/-- “An arithmetic structure interprets 0, successor, addition, multiplication and <.”
(Appendices A.1 and A.8) -/
structure ArithStructure where
  Carrier : Type
  nonempty : Nonempty Carrier
  zero : Carrier
  succ : Carrier → Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  lt : Carrier → Carrier → Prop

/-- “Interpretation of an arithmetic term in a structure.” (Appendix A.8) -/
def ArithTerm.eval (M : ArithStructure) (ρ : ℕ → M.Carrier) : ArithTerm → M.Carrier
  | .var x => ρ x
  | .zero => M.zero
  | .succ t => M.succ (t.eval M ρ)
  | .add t u => M.add (t.eval M ρ) (u.eval M ρ)
  | .mul t u => M.mul (t.eval M ρ) (u.eval M ρ)

/-- “Satisfaction of an arithmetic formula in a structure.” (Appendix A.8) -/
def ArithFormula.Holds (M : ArithStructure) (ρ : ℕ → M.Carrier) :
    ArithFormula → Prop
  | .eq t u => t.eval M ρ = u.eval M ρ
  | .lt t u => M.lt (t.eval M ρ) (u.eval M ρ)
  | .neg φ => ¬ φ.Holds M ρ
  | .and φ ψ => φ.Holds M ρ ∧ ψ.Holds M ρ
  | .exists x φ => ∃ a, φ.Holds M (Function.update ρ x a)

/-- “The standard arithmetic structure on ℕ.” (Appendix A.8) -/
def standardArithmetic : ArithStructure where
  Carrier := ℕ
  nonempty := ⟨0⟩
  zero := Nat.zero
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  lt := Nat.lt

/-- “Truth in the natural numbers.” (Appendix A.1) -/
def TrueInNat (φ : ArithFormula) : Prop :=
  φ.Holds standardArithmetic (fun _ => Nat.zero)

/-- “The set of true arithmetic sentences.” (Appendix A.1) -/
def ArithmeticTruth : Set ArithFormula :=
  {φ | IsArithSentence φ ∧ TrueInNat φ}

/-- “Substitution of a term for the free occurrences of a variable in a term.”
(Appendix B.13) -/
def ArithTerm.subst (t : ArithTerm) (x : ℕ) (r : ArithTerm) : ArithTerm :=
  match t with
  | .var y => if y = x then r else .var y
  | .zero => .zero
  | .succ u => .succ (u.subst x r)
  | .add u v => .add (u.subst x r) (v.subst x r)
  | .mul u v => .mul (u.subst x r) (v.subst x r)

/-- “Substitution of a term for the free occurrences of a variable in a formula.”
(Appendix B.13) This named-variable substitution stops at a binder for the same variable. -/
def ArithFormula.subst (φ : ArithFormula) (x : ℕ) (r : ArithTerm) : ArithFormula :=
  match φ with
  | .eq t u => .eq (t.subst x r) (u.subst x r)
  | .lt t u => .lt (t.subst x r) (u.subst x r)
  | .neg ψ => .neg (ψ.subst x r)
  | .and ψ χ => .and (ψ.subst x r) (χ.subst x r)
  | .exists y ψ =>
      if y = x then .exists y ψ else .exists y (ψ.subst x r)
termination_by sizeOf φ
decreasing_by all_goals simp_wf

/-- “The numeral denoting a natural number.” (Appendix B.13) -/
def arithNumeral : ℕ → ArithTerm
  | 0 => .zero
  | n + 1 => .succ (arithNumeral n)

/-- “The formula ∀x φ, represented using ¬ and ∃.” (Appendix A.1) -/
def arithForall (x : ℕ) (φ : ArithFormula) : ArithFormula :=
  .neg (.exists x (.neg φ))

/-- “The formula φ → ψ, represented using ¬ and ∧.” (Appendix A.1) -/
def arithImp (φ ψ : ArithFormula) : ArithFormula := .neg (.and φ (.neg ψ))

/-- “The formula φ ↔ ψ, represented using ¬ and ∧.” (Appendix A.8) -/
def arithIff (φ ψ : ArithFormula) : ArithFormula :=
  .and (arithImp φ ψ) (arithImp ψ φ)

/-- “Universal closure of a formula over its variables.” (Appendix A.8) -/
def ArithTerm.varBound : ArithTerm → ℕ
  | .var x => x + 1
  | .zero => 0
  | .succ t => t.varBound
  | .add t u => max t.varBound u.varBound
  | .mul t u => max t.varBound u.varBound

/-- “A finite bound containing every free variable of a formula.” (Appendix A.8) -/
def ArithFormula.varBound : ArithFormula → ℕ
  | .eq t u => max t.varBound u.varBound
  | .lt t u => max t.varBound u.varBound
  | .neg φ => φ.varBound
  | .and φ ψ => max φ.varBound ψ.varBound
  | .exists x φ => max (x + 1) φ.varBound

/-- “Universal closure of a formula over all its finitely many variables.” (Appendix A.8) -/
def closeArithFormula (φ : ArithFormula) : ArithFormula :=
  (List.range φ.varBound).foldr arithForall φ

/-- “The induction axiom for a formula.” (Appendix A.8) -/
def arithInductionAxiom (φ : ArithFormula) (x : ℕ) : ArithFormula :=
  closeArithFormula
    (arithImp
      (.and (φ.subst x .zero)
        (arithForall x (arithImp φ (φ.subst x (.succ (.var x))))))
      (arithForall x φ))

/-- “The order axioms of arithmetic.” (Appendix A.8) -/
def arithOrderAxiom (x y : ℕ) : ArithFormula :=
  let z := max x y + 1
  closeArithFormula
    (arithIff (.lt (.var x) (.var y))
      (.exists z (.eq (.add (.var x) (.succ (.var z))) (.var y))))

/-- “Peano arithmetic consists of the usual axioms for successor, addition,
multiplication and order, and of the induction axiom for every formula.” (Appendix A.8) -/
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
  (∃ x y, φ = arithOrderAxiom x y) ∨
  (∃ ψ x, φ = arithInductionAxiom ψ x) }

/-- “Elementary arithmetic is contained in the formal system.” (Appendix A.1)
The text does not define this base theory. We interpret it as the non-induction
successor, addition, multiplication and order axioms listed in Appendix A.8. -/
def ElementaryArithmeticAxioms : Set ArithFormula := {φ |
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
  (∃ x y, φ = arithOrderAxiom x y) }

/-- “A logical validity is true in every nonempty arithmetic structure.” (Appendix A.8;
chosen logical axiom convention for the derivability relation below) -/
def ArithLogicalValidity (φ : ArithFormula) : Prop :=
  ∀ M : ArithStructure, ∀ ρ : ℕ → M.Carrier, φ.Holds M ρ

/-- “A theory derives formulas from its assumptions, logical axioms and PA axioms.”
(Appendix A.8; explicit derivability relation used for consistency) -/
inductive ArithDerivable (T : Set ArithFormula) : ArithFormula → Prop
  | assumption {φ} : φ ∈ T → ArithDerivable T φ
  | paAxiom {φ} : φ ∈ PA → ArithDerivable T φ
  | logicalAxiom {φ} : ArithLogicalValidity φ → ArithDerivable T φ
  | modusPonens {φ ψ} : ArithDerivable T (arithImp φ ψ) →
      ArithDerivable T φ → ArithDerivable T ψ
  | generalization {φ x} : ArithDerivable T φ →
      ArithDerivable T (arithForall x φ)

/-- “A theory is consistent if no contradiction can be derived from it.” (Appendix A.8)
Contradiction is represented by ¬(0 = 0). -/
def SyntacticallyConsistent (T : Set ArithFormula) : Prop :=
  ¬ ArithDerivable T (.neg (.eq .zero .zero))

/-- “A complete, consistent extension of PA.” (Definition of H4, §B.12)
The theory is deductively closed, contains PA, decides each sentence, and derives
no contradiction in the explicit calculus above. -/
def CompleteConsistentExtensionPA (T : Set ArithFormula) : Prop :=
  PA ⊆ T ∧
  (∀ φ, φ ∈ T → IsArithSentence φ) ∧
  (∀ φ, IsArithSentence φ → φ ∈ T ∨ .neg φ ∈ T) ∧
  (∀ φ, IsArithSentence φ → ArithDerivable T φ → φ ∈ T) ∧
  SyntacticallyConsistent T

/-- “A quantifier-free arithmetic formula.” (Appendix A.8) -/
inductive IsQuantifierFree : ArithFormula → Prop
  | eq (t u : ArithTerm) : IsQuantifierFree (.eq t u)
  | lt (t u : ArithTerm) : IsQuantifierFree (.lt t u)
  | neg {φ} : IsQuantifierFree φ → IsQuantifierFree (.neg φ)
  | and {φ ψ} : IsQuantifierFree φ → IsQuantifierFree ψ → IsQuantifierFree (.and φ ψ)

/-- “A bounded formula.” (Appendix A.8) -/
inductive IsBoundedFormula : ArithFormula → Prop
  | eq (t u : ArithTerm) : IsBoundedFormula (.eq t u)
  | lt (t u : ArithTerm) : IsBoundedFormula (.lt t u)
  | neg {φ} : IsBoundedFormula φ → IsBoundedFormula (.neg φ)
  | and {φ ψ} : IsBoundedFormula φ → IsBoundedFormula ψ → IsBoundedFormula (.and φ ψ)
  | existsBounded {x : ℕ} {t : ArithTerm} {φ : ArithFormula}
      (hbound : x ∉ t.freeVars) (hbody : IsBoundedFormula φ) :
      IsBoundedFormula (.exists x (.and (.lt (.var x) t) φ))

/-- “A Π₁ sentence has the form ∀x δ(x), where every quantifier of δ is bounded.”
(Appendix A.8) -/
inductive IsPiOneFormula : ArithFormula → Prop
  | bounded {φ} : IsBoundedFormula φ → IsPiOneFormula φ
  | forall {x φ} : IsPiOneFormula φ →
      IsPiOneFormula (.neg (.exists x (.neg φ)))

/-- “σ₀, σ₁, … is a computable enumeration without repetition of all arithmetic
sentences, and ψ₀, ψ₁, … is a computable enumeration of the Π₁ sentences.”
(Appendix A.1) Code functions are total computable number-valued encodings, and
`decode_correct` makes the represented syntax recoverable. -/
structure ArithmeticEnumeration where
  sentence : ℕ → ArithFormula
  sentenceCode : ℕ → ℕ
  sentenceCode_computable : Computable sentenceCode
  sentenceCode_correct : ∀ n,
    Encodable.decode (sentenceCode n) = some (sentence n)
  sentence_injective : Function.Injective sentence
  sentence_is_sentence : ∀ n, IsArithSentence (sentence n)
  sentence_complete : ∀ φ, IsArithSentence φ → ∃ n, sentence n = φ
  piOne : ℕ → ArithFormula
  piOneCode : ℕ → ℕ
  piOneCode_computable : Computable piOneCode
  piOneCode_correct : ∀ n,
    Encodable.decode (piOneCode n) = some (piOne n)
  piOne_is_sentence : ∀ n, IsArithSentence (piOne n)
  piOne_is_piOne : ∀ n, IsPiOneFormula (piOne n)
  piOne_complete : ∀ φ, IsArithSentence φ → IsPiOneFormula φ → ∃ n, piOne n = φ

/-- An arithmetic enumeration exists: the syntax is countable and effectively coded. -/
theorem nonempty_ArithmeticEnumeration : Nonempty ArithmeticEnumeration := by
  sorry

/-- “The set of indices of true Π₁ sentences.” (Lemma 11, §B.11) -/
def TruePiOneIndices (E : ArithmeticEnumeration) : Set ℕ :=
  {n | TrueInNat (E.piOne n)}

/-- “A set is enumerable.” (Lemma 11, §B.11) -/
def EnumerableSet (S : Set ℕ) : Prop :=
  ∃ e : ℕ → Option ℕ, Computable e ∧
    ∀ n, n ∈ S ↔ ∃ k, e k = some n

/-- “A set is decidable.” (Lemma 11, §B.11) -/
def DecidableSet (S : Set ℕ) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ n, d n = true ↔ n ∈ S

/-- “The set of indices of true Π₁ sentences is not decidable, but its complement
is enumerable.” (Lemma 11, §B.11) -/
theorem spec_11 (E : ArithmeticEnumeration) :
    ¬ DecidableSet (TruePiOneIndices E) ∧
      EnumerableSet (TruePiOneIndices E)ᶜ := by
  sorry

/-- “Effective refutability in the limit is effective limit verification of the complement.”
(Appendix A.3) -/
def EffectivelyRefutableInLimit (H : Set Behaviour) : Prop :=
  EffectivelyVerifiableInLimit Hᶜ

/-- “A hypothesis excludes every machine.” (Theorem 9 and Table 4, §B.12) -/
def ExcludesEveryMachine (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H → ¬ Computable ω

/-- H1: “If ω(n)=1, then ψₙ is true, for every n.” (§B.12) -/
def H1 (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | ∀ n, ω n = true → TrueInNat (E.piOne n)}

/-- H2: “If ψₙ is true, then ω(n)=1, for every n.” (§B.12) -/
def H2 (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | ∀ n, TrueInNat (E.piOne n) → ω n = true}

/-- “The characteristic sequence of the set of true Π₁ sentences.” (Definition of H3, §B.12) -/
noncomputable def TruePiOneCharacteristic (E : ArithmeticEnumeration) : Behaviour := by
  classical
  exact fun n => decide (TrueInNat (E.piOne n))

/-- H3: “H1 ∩ H2 = {χ_T}.” (§B.12) -/
def H3 (E : ArithmeticEnumeration) : Set Behaviour := H1 E ∩ H2 E

/-- “The asserted theory is {σₙ : ω(n)=1}.” (§B.12) -/
def AssertedTheory (E : ArithmeticEnumeration) (ω : Behaviour) : Set ArithFormula :=
  {φ | ∃ n, ω n = true ∧ E.sentence n = φ}

/-- H4: “The set {σₙ : ω(n)=1} is a complete, consistent extension of PA.” (§B.12) -/
def H4 (E : ArithmeticEnumeration) : Set Behaviour :=
  {ω | CompleteConsistentExtensionPA (AssertedTheory E ω)}

/-- “H1 excludes no machine; it is refutable with certainty and in the limit,
and verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H1 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H1 E) ∧
    EffectivelyRefutableWithCertainty (H1 E) ∧
    EffectivelyRefutableInLimit (H1 E) ∧
    EffectivelyVerifiableInLimit (H1 E) := by
  sorry

/-- “H2 excludes no machine; it is not refutable with certainty, is refutable in the
limit, and is not verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H2 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H2 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H2 E) ∧
    EffectivelyRefutableInLimit (H2 E) ∧
    ¬ EffectivelyVerifiableInLimit (H2 E) := by
  sorry

/-- “H3 excludes every machine; it is not refutable with certainty, is refutable in the
limit, and is not verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H3 (E : ArithmeticEnumeration) :
    H3 E = {TruePiOneCharacteristic E} ∧
    ExcludesEveryMachine (H3 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H3 E) ∧
    EffectivelyRefutableInLimit (H3 E) ∧
    ¬ EffectivelyVerifiableInLimit (H3 E) := by
  sorry

/-- “H4 excludes every machine; it is refutable with certainty, refutable in the
limit, and verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H4 (E : ArithmeticEnumeration) :
    ExcludesEveryMachine (H4 E) ∧
    EffectivelyRefutableWithCertainty (H4 E) ∧
    EffectivelyRefutableInLimit (H4 E) ∧
    EffectivelyVerifiableInLimit (H4 E) := by
  sorry

/-- “H4 is nonempty.” (Proposition 12, §B.12) -/
theorem spec_12_nonempty (E : ArithmeticEnumeration) : (H4 E).Nonempty := by
  sorry
