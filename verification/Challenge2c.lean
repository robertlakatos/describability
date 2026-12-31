import Challenge2b

open MeasureTheory
open scoped ENNReal
open Classical

/-! Tarski witnesses, the certifiability limit, and well-ordering/notation systems.
    These are the additional items requested in feedback round 1. -/

/-- “The answer and witness at question n are a pair (tₙ,wₙ).” (Appendix B.13) -/
def TarskiEntry (y : NatBehaviour) (n : ℕ) : Bool × ℕ :=
  (Encodable.decode (y n)).getD (false, 0)

/-- “The answer tₙ is the truth value of σₙ.” (Appendix B.13) -/
noncomputable def TarskiTruthBit (E : ArithmeticEnumeration) (n : ℕ) : Bool :=
  decide (TrueInNat (E.sentence n))

/-- “For a true existential sentence the witness is the smallest natural number
making its matrix true; otherwise the witness is zero.” (Appendix B.13) -/
noncomputable def TarskiLeastWitness (E : ArithmeticEnumeration) (n : ℕ) : ℕ :=
  match E.sentence n with
  | .exists x φ =>
      if h : ∃ m, TrueInNat (φ.subst x (arithNumeral m)) then Nat.find h else 0
  | _ => 0

/-- “The unique Tarski behaviour gives every sentence its truth value and the
smallest witness for each true existential sentence.” (Proposition 13, §B.13) -/
noncomputable def CanonicalTarskiBehaviour (E : ArithmeticEnumeration) : NatBehaviour :=
  fun n => Encodable.encode (TarskiTruthBit E n, TarskiLeastWitness E n)

/-- “The five clauses defining H5 hold for every question.” (Appendix B.13) -/
def TarskiClause (E : ArithmeticEnumeration) (y : NatBehaviour) (n : ℕ) : Prop :=
  let (t, w) := TarskiEntry y n
  Encodable.decode (y n) = some (t, w) ∧
  (match E.sentence n with
   | .eq _ _ => t = TarskiTruthBit E n ∧ w = 0
   | .lt _ _ => t = TarskiTruthBit E n ∧ w = 0
   | .neg ψ =>
       (∃ k, E.sentence k = ψ ∧ t = !(TarskiEntry y k).1) ∧ w = 0
   | .and ψ χ =>
       (∃ k l, E.sentence k = ψ ∧ E.sentence l = χ ∧
          t = ((TarskiEntry y k).1 && (TarskiEntry y l).1)) ∧ w = 0
   | .exists x ψ =>
       (if t then
          (∃ k, E.sentence k = ψ.subst x (arithNumeral w) ∧
            (TarskiEntry y k).1 = true) ∧
          (∀ m, m < w → ∃ k, E.sentence k = ψ.subst x (arithNumeral m) ∧
            (TarskiEntry y k).1 = false)
        else
          (∀ m, ∃ k, E.sentence k = ψ.subst x (arithNumeral m) ∧
            (TarskiEntry y k).1 = false)) ∧
       (t = false → w = 0))

/-- “H5 consists of behaviours satisfying all five Tarski-witness clauses for every n.”
(Appendix B.13) -/
def H5 (E : ArithmeticEnumeration) : Set NatBehaviour :=
  {y | ∀ n, TarskiClause E y n}

/-- “The canonical Tarski behaviour belongs to H5.” (Proposition 13, §B.13) -/
theorem spec_13_element (E : ArithmeticEnumeration) :
    H5 E = {CanonicalTarskiBehaviour E} := by
  sorry

/-- “H5 excludes every machine.” (Proposition 13, §B.13) -/
theorem spec_13_excludes (E : ArithmeticEnumeration) :
    ∀ y, y ∈ H5 E → ¬ Computable y := by
  sorry

/-- “H5 is effectively refutable with certainty.” (Proposition 13, §B.13) -/
theorem spec_13_refutable (E : ArithmeticEnumeration) :
    EffectivelyRefutableNatWithCertainty (H5 E) := by
  sorry

/-- “The characteristic function χ_TA of true arithmetic has a witness format
that is effectively refutable with certainty.” (Proposition 13, §B.13) -/
noncomputable def TrueArithmeticCharacteristic (E : ArithmeticEnumeration) : ℕ → ℕ :=
  fun n => if TrueInNat (E.sentence n) then 1 else 0

/-- “χ_TA has a witness format whose hypothesis is H5.” (Proposition 13, §B.13) -/
theorem spec_13_format (E : ArithmeticEnumeration) :
    ∃ Φ : TuringFunctional,
      IsWitnessFormat (TrueArithmeticCharacteristic E) Φ (H5 E) ∧
      EffectivelyRefutableNatWithCertainty (H5 E) := by
  sorry

/-- “There is an effectively refutable-with-certainty witness format for f.”
(Theorem 14, §B.14) -/
def HasEffectiveNatRefutableWitnessFormat (f : ℕ → ℕ) : Prop :=
  HasEffectivelyRefutableWitnessFormat f

/-- “There is an effectively limit-verifiable witness format for f.”
(Theorem 14, §B.14) -/
def HasEffectiveNatLimitWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
    IsWitnessFormat f Φ H ∧
    ∃ M : NatMethod, Computable M ∧
      ∀ y, y ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (natPrefix y n) = true

/-- “If f is hyperarithmetical, it has a witness format whose H is effectively
refutable with certainty.” (Theorem 14(a), §B.14) -/
theorem spec_14a (f : ℕ → ℕ) (hf : Hyperarithmetical f) :
    HasEffectiveNatRefutableWitnessFormat f := by
  sorry

/-- “A set of natural-number answer sequences is Σ¹₁ if it is the projection of
a computable tree on pairs of finite sequences.” (Appendix A.5; Theorem 14, §B.14) -/
def Sigma11NatClass (H : Set NatBehaviour) : Prop :=
  ∃ T : List ℕ × List ℕ → Bool, Computable T ∧
    ∀ y, y ∈ H ↔ ∃ z : NatBehaviour,
      ∀ n, T (natPrefix y n, natPrefix z n) = true

/-- “If f is not hyperarithmetical, it has no parameter-free Σ¹₁ witness format;
in particular, no effective refutation-with-certainty or limit-verification format.”
(Theorem 14(b), §B.14) -/
theorem spec_14b (f : ℕ → ℕ) (hf : ¬ Hyperarithmetical f) :
    (¬ ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
        IsWitnessFormat f Φ H ∧ Sigma11NatClass H) ∧
    ¬ HasEffectiveNatRefutableWitnessFormat f ∧
    ¬ HasEffectiveNatLimitWitnessFormat f := by
  sorry

/-- “A witness format is effectively refutable with certainty exactly when it is
effectively verifiable in the limit.” (Theorem 14, §B.14) -/
theorem spec_14_limit (f : ℕ → ℕ) :
    HasEffectiveNatRefutableWitnessFormat f ↔ HasEffectiveNatLimitWitnessFormat f := by
  sorry

/-- “The characterization of Theorem 14 also holds for Σ¹₁ witness formats.”
(Theorem 14, §B.14) -/
def HasSigma11NatWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
    IsWitnessFormat f Φ H ∧ Sigma11NatClass H

/-- “A witness format with a parameter-free Σ¹₁ hypothesis exists exactly for
hyperarithmetical f.” (Theorem 14, §B.14) -/
theorem spec_14_sigma (f : ℕ → ℕ) :
    HasSigma11NatWitnessFormat f ↔ Hyperarithmetical f := by
  sorry

/-- “The usual enumeration φ₀,φ₁,… of partial computable functions, with a
computable pairing code for two inputs.” (Appendix A.8) -/
structure PartialComputableIndexing where
  pairCode : ℕ × ℕ → ℕ
  pairCode_computable : Computable pairCode
  pairCode_injective : Function.Injective pairCode
  eval : ℕ × ℕ → Option ℕ
  eval_computable : Computable eval
  universal : ∀ f : ℕ → Option ℕ, Computable f →
    ∃ e, ∀ n, eval (e, n) = f n

/-- “The relation computed by φₑ is a≤b when φₑ(⟨a,b⟩)=1.” (Appendix A.8) -/
def IndexedLe (E : PartialComputableIndexing) (e a b : ℕ) : Prop :=
  E.eval (e, E.pairCode (a, b)) = some 1

/-- “The field of the computed ordering consists of the a with a≤a.” (Appendix A.8) -/
def IndexedField (E : PartialComputableIndexing) (e a : ℕ) : Prop :=
  IndexedLe E e a a

/-- “The strict part of the computed ordering.” (Appendix A.8) -/
def IndexedLt (E : PartialComputableIndexing) (e a b : ℕ) : Prop :=
  IndexedLe E e a b ∧ ¬ IndexedLe E e b a

/-- “The index e computes a well-ordering on the field of its relation.”
(Corollary 15, §B.15) -/
def IsWellOrderingIndex (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  (∀ a b, ∃ v, E.eval (e, E.pairCode (a, b)) = some v ∧ (v = 0 ∨ v = 1)) ∧
  (∀ a, IndexedField E e a → IndexedLe E e a a) ∧
  (∀ a b, IndexedField E e a → IndexedField E e b →
    IndexedLe E e a b ∨ IndexedLe E e b a) ∧
  (∀ a b, IndexedField E e a → IndexedField E e b →
    IndexedLe E e a b → IndexedLe E e b a → a = b) ∧
  (∀ a b c, IndexedLe E e a b → IndexedLe E e b c → IndexedLe E e a c) ∧
  WellFounded (fun a b => IndexedField E e a ∧ IndexedField E e b ∧ IndexedLt E e a b)

/-- “W is the set of indices whose computed binary relation is a well-ordering.”
(Corollary 15, §B.15) -/
def WellOrderingIndices (E : PartialComputableIndexing) : Set ℕ :=
  {e | IsWellOrderingIndex E e}

/-- “A set is Π¹₁-complete if it is Π¹₁ and every Π¹₁ set computably many-one
reduces to it.” (Corollary 15, §B.15) -/
def Pi11Definable (A : Set ℕ) : Prop := Sigma11Definable Aᶜ

/-- “A computable many-one reduction maps membership in A exactly to membership in B.”
(Corollary 15, §B.15) -/
def ComputableManyOneReduces (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, n ∈ A ↔ f n ∈ B

/-- “A Π¹₁-complete set is Π¹₁ and every Π¹₁ set many-one reduces to it.”
(Corollary 15, §B.15) -/
def Pi11Complete (A : Set ℕ) : Prop :=
  Pi11Definable A ∧ ∀ B : Set ℕ, Pi11Definable B → ComputableManyOneReduces B A

/-- “The characteristic function of a set, coded with values 0 and 1.” (Corollary 15, §B.15) -/
noncomputable def SetCharacteristic (A : Set ℕ) : ℕ → ℕ := by
  classical
  exact fun n => if n ∈ A then 1 else 0

/-- “W is Π¹₁-complete, hence not Σ¹₁ or hyperarithmetical; well-order recognition
has no effectively refutable or limit-verifiable witness format.” (Corollary 15, §B.15) -/
theorem spec_15_W (E : PartialComputableIndexing) :
    Pi11Complete (WellOrderingIndices E) ∧
    ¬ Sigma11Definable (WellOrderingIndices E) ∧
    ¬ Hyperarithmetical (SetCharacteristic (WellOrderingIndices E)) ∧
    ¬ HasEffectiveNatRefutableWitnessFormat (SetCharacteristic (WellOrderingIndices E)) ∧
    ¬ HasEffectiveNatLimitWitnessFormat (SetCharacteristic (WellOrderingIndices E)) := by
  sorry

/-- “A Kleene notation system contains 1 and is closed under successor and
computable increasing limits, and its notation ordering is transitive.”
(Appendix A.8) -/
structure KleeneNotationSystem (E : PartialComputableIndexing) where
  notations : Set ℕ
  ltO : ℕ → ℕ → Prop
  one_mem : 1 ∈ notations
  successor_mem : ∀ a, a ∈ notations → 2 ^ a ∈ notations
  successor_lt : ∀ a, a ∈ notations → ltO a (2 ^ a)
  limit_mem : ∀ e,
    (∀ n, ∃ a, E.eval (e, n) = some a ∧ a ∈ notations) →
    (∀ n, ∀ a b, E.eval (e, n) = some a → E.eval (e, n + 1) = some b →
      ltO a b) →
    3 * 5 ^ e ∈ notations
  limit_lt : ∀ e,
    (∀ n, ∃ a, E.eval (e, n) = some a ∧ a ∈ notations) →
    (∀ n, ∀ a b, E.eval (e, n) = some a → E.eval (e, n + 1) = some b →
      ltO a b) →
    ∀ n a, E.eval (e, n) = some a → ltO a (3 * 5 ^ e)
  lt_trans : ∀ a b c, ltO a b → ltO b c → ltO a c

/-- “Kleene’s O is the smallest system of notations with the stated closure
properties.” (Appendix A.8) -/
def KleeneO (E : PartialComputableIndexing) : Set ℕ :=
  {a | ∀ S : KleeneNotationSystem E, a ∈ S.notations}

/-- “The transitive notation ordering <_O.” (Appendix A.8) -/
def KleeneLt (E : PartialComputableIndexing) (a b : ℕ) : Prop :=
  ∀ S : KleeneNotationSystem E, S.ltO a b

/-- “The characteristic function of Kleene’s O, coded with values 0 and 1.”
(Corollary 15, §B.15) -/
noncomputable def KleeneOCharacteristic (E : PartialComputableIndexing) : ℕ → ℕ :=
  SetCharacteristic (KleeneO E)

/-- “Kleene’s O is Π¹₁-complete, hence its recognition has no effectively
refutable-with-certainty or limit-verifiable witness format.” (Corollary 15, §B.15) -/
theorem spec_15_O (E : PartialComputableIndexing) :
    Pi11Complete (KleeneO E) ∧
    ¬ Sigma11Definable (KleeneO E) ∧
    ¬ Hyperarithmetical (KleeneOCharacteristic E) ∧
    ¬ HasEffectiveNatRefutableWitnessFormat (KleeneOCharacteristic E) ∧
    ¬ HasEffectiveNatLimitWitnessFormat (KleeneOCharacteristic E) := by
  sorry
