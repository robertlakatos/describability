import NegativeLemmas
import Describability

/-!
# Empty and false statements in part two of the independent specification, second version

`Challenge2.lean`, `Challenge2b.lean`, `Challenge2c.lean`, `Challenge3b.lean` and `Challenge4b.lean`, as frozen
in commit `51f849d`, do not compile, so this file does not import them. The empty and the false statements have since been removed from
the specification; `Challenge5a.lean`, `Challenge6.lean` and `Challenge6b.lean` replace them. The definitions marked
"Copied from" are copied from them word for word; only the namespace is ours. There is one exception: `ArithDerivable`,
`SyntacticallyConsistent` and `CompleteConsistentExtensionPA` take the set `PA` as a parameter, because the
definition of `PA` contains the substitution that does not compile. The result holds for every set `PA`.

* No theory satisfies `CompleteConsistentExtensionPA`, because derivability also yields open formulas and
  a theory may contain only sentences. So `H4 E` is empty: `spec_12_nonempty` is false and
  `spec_12_H4` speaks of the empty hypothesis.
  This concerns the second version only: the third version of `Challenge2.lean` (commit `0f6184d`) asks only
  for the derivable sentences, and there `spec_12_nonempty` and `spec_12_H4` are proved (`Solution2.lean`).
* `UniversalBinaryPrinter`, `PartialComputableIndexing` and `OracleProgramEnumeration` have no instance, by
  diagonalization: each of them asks for a total computable function that is universal for the total
  computable functions. So every statement about "every such machine" is empty: `spec_3`, `spec_3_data`,
  `spec_15_W`, `spec_15_O`, `spec_18d_O`, `spec_22d`, `spec_22d_halting`.
* `ComplexityClaim` has no `Encodable` instance, because it contains every infinite sequence.
* `spec_21d` is false: it transfers Theorem 9 to hypotheses whose complement is verified in the limit.
-/

open MeasureTheory
open scoped ENNReal

namespace Frozen2

/-! ## No complete, consistent extension in the sense of the specification -/

/-- Copied from `Challenge2.lean`: “The arithmetic terms use 0, successor, addition and multiplication.” (Appendix A.8) -/
inductive ArithTerm where
  | var : ℕ → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  deriving DecidableEq, Repr, Encodable

/-- Copied from `Challenge2.lean`: “Arithmetic formulas use equality, order, negation, conjunction and existential
quantification.” (Appendices A.1 and A.8) -/
inductive ArithFormula where
  | eq : ArithTerm → ArithTerm → ArithFormula
  | lt : ArithTerm → ArithTerm → ArithFormula
  | neg : ArithFormula → ArithFormula
  | and : ArithFormula → ArithFormula → ArithFormula
  | exists : ℕ → ArithFormula → ArithFormula
  deriving DecidableEq, Repr, Encodable

/-- Copied from `Challenge2.lean`: “The free variables of a term.” (Appendix A.8) -/
def ArithTerm.freeVars : ArithTerm → Finset ℕ
  | .var x => {x}
  | .zero => ∅
  | .succ t => t.freeVars
  | .add t u => t.freeVars ∪ u.freeVars
  | .mul t u => t.freeVars ∪ u.freeVars

/-- Copied from `Challenge2.lean`: “The free variables of a formula.” (Appendix A.8) -/
def ArithFormula.freeVars : ArithFormula → Finset ℕ
  | .eq t u => t.freeVars ∪ u.freeVars
  | .lt t u => t.freeVars ∪ u.freeVars
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists x φ => φ.freeVars.erase x

/-- Copied from `Challenge2.lean`: “A sentence of arithmetic is a formula with no free variables.” (Appendix A.1) -/
def IsArithSentence (φ : ArithFormula) : Prop := φ.freeVars = ∅

/-- Copied from `Challenge2.lean`: “An arithmetic structure interprets 0, successor, addition, multiplication and <.”
(Appendices A.1 and A.8) -/
structure ArithStructure where
  Carrier : Type
  nonempty : Nonempty Carrier
  zero : Carrier
  succ : Carrier → Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  lt : Carrier → Carrier → Prop

/-- Copied from `Challenge2.lean`: “Interpretation of an arithmetic term in a structure.” (Appendix A.8) -/
def ArithTerm.eval (M : ArithStructure) (ρ : ℕ → M.Carrier) : ArithTerm → M.Carrier
  | .var x => ρ x
  | .zero => M.zero
  | .succ t => M.succ (t.eval M ρ)
  | .add t u => M.add (t.eval M ρ) (u.eval M ρ)
  | .mul t u => M.mul (t.eval M ρ) (u.eval M ρ)

/-- Copied from `Challenge2.lean`: “Satisfaction of an arithmetic formula in a structure.” (Appendix A.8) -/
def ArithFormula.Holds (M : ArithStructure) (ρ : ℕ → M.Carrier) :
    ArithFormula → Prop
  | .eq t u => t.eval M ρ = u.eval M ρ
  | .lt t u => M.lt (t.eval M ρ) (u.eval M ρ)
  | .neg φ => ¬ φ.Holds M ρ
  | .and φ ψ => φ.Holds M ρ ∧ ψ.Holds M ρ
  | .exists x φ => ∃ a, φ.Holds M (Function.update ρ x a)

/-- Copied from `Challenge2.lean`: “The formula ∀x φ, represented using ¬ and ∃.” (Appendix A.1) -/
def arithForall (x : ℕ) (φ : ArithFormula) : ArithFormula :=
  .neg (.exists x (.neg φ))

/-- Copied from `Challenge2.lean`: “The formula φ → ψ, represented using ¬ and ∧.” (Appendix A.1) -/
def arithImp (φ ψ : ArithFormula) : ArithFormula := .neg (.and φ (.neg ψ))

/-- Copied from `Challenge2.lean`: “A logical validity is true in every nonempty arithmetic structure.” (Appendix A.8;
chosen logical axiom convention for the derivability relation below) -/
def ArithLogicalValidity (φ : ArithFormula) : Prop :=
  ∀ M : ArithStructure, ∀ ρ : ℕ → M.Carrier, φ.Holds M ρ

/-- Copied from `Challenge2.lean`, with `PA` as a parameter: derivability. -/
inductive ArithDerivable (PA T : Set ArithFormula) : ArithFormula → Prop
  | assumption {φ} : φ ∈ T → ArithDerivable PA T φ
  | paAxiom {φ} : φ ∈ PA → ArithDerivable PA T φ
  | logicalAxiom {φ} : ArithLogicalValidity φ → ArithDerivable PA T φ
  | modusPonens {φ ψ} : ArithDerivable PA T (arithImp φ ψ) →
      ArithDerivable PA T φ → ArithDerivable PA T ψ
  | generalization {φ x} : ArithDerivable PA T φ →
      ArithDerivable PA T (arithForall x φ)

/-- Copied from `Challenge2.lean`, with `PA` as a parameter: consistency. -/
def SyntacticallyConsistent (PA T : Set ArithFormula) : Prop :=
  ¬ ArithDerivable PA T (.neg (.eq .zero .zero))

/-- Copied from `Challenge2.lean`, with `PA` as a parameter: “A complete, consistent extension of PA.” -/
def CompleteConsistentExtensionPA (PA T : Set ArithFormula) : Prop :=
  PA ⊆ T ∧
  (∀ φ, φ ∈ T → IsArithSentence φ) ∧
  (∀ φ, IsArithSentence φ → φ ∈ T ∨ .neg φ ∈ T) ∧
  (∀ φ, ArithDerivable PA T φ → φ ∈ T) ∧
  SyntacticallyConsistent PA T

/-- No theory is a complete, consistent extension in this sense: the open formula x₀ = x₀ is logically valid,
hence derivable, hence in the theory, but it is not a sentence. So `H4 E` is empty for every `E`, and
`spec_12_nonempty` is false. Label: refutation of a specified statement. -/
theorem no_completeConsistentExtension (PA T : Set ArithFormula) :
    ¬ CompleteConsistentExtensionPA PA T := by
  rintro ⟨-, hs, -, hd, -⟩
  have h := hs _ (hd (.eq (.var 0) (.var 0)) (.logicalAxiom fun _ _ => rfl))
  simp [IsArithSentence, ArithFormula.freeVars, ArithTerm.freeVars] at h

#print axioms Frozen2.no_completeConsistentExtension

/-! ## Universal machines whose output is a total computable function -/

/-- Diagonalization: no total computable function of two arguments is universal for the total computable
functions. Auxiliary lemma of the refutations. -/
theorem no_total_universal {β : Type} [Primcodable β] (U : ℕ → ℕ → Option β) (b : β)
    (hU : Computable fun p : ℕ × ℕ => U p.1 p.2) :
    ∃ d : ℕ → Option β, Computable d ∧ ∀ e, d e ≠ U e e := by
  refine ⟨fun n => bif (U n n).isSome then none else some b, ?_, fun e => ?_⟩
  · exact Computable.cond (Primrec.option_isSome.to_comp.comp (hU.comp (Computable.id.pair Computable.id)))
      (Computable.const none) (Computable.const (some b))
  · change (bif (U e e).isSome then none else some b) ≠ U e e
    cases h : U e e <;> simp

#print axioms Frozen2.no_total_universal

/-- Copied from `Challenge2b.lean`: “A program is a finite binary string.” (Appendix A.8) -/
abbrev BinaryProgram := List Bool

/-- Copied from `Challenge2b.lean`: “A printer outputs the bits of a sequence when it is given a finite binary program.”
(Appendices A.8 and B.3) -/
structure BinaryPrinter where
  output : BinaryProgram → ℕ → Option Bool
  output_computable : Computable (fun p : BinaryProgram × ℕ => output p.1 p.2)

/-- Copied from `Challenge2b.lean`: “The fixed universal machine imitates every other machine with a constant
additive overhead in program length.” (Appendix A.8) -/
structure UniversalBinaryPrinter extends BinaryPrinter where
  translates : ∀ P : BinaryPrinter, ∃ compiler : BinaryProgram → BinaryProgram,
    Computable compiler ∧ ∃ c : ℕ, ∀ p,
      (compiler p).length ≤ p.length + c ∧
      ∀ n, output (compiler p) n = P.output p n

/-- There is no universal printer in this sense, so `spec_3` and `spec_3_data` speak of nothing.
Label: refutation (emptiness) of a specified definition. -/
theorem isEmpty_universalBinaryPrinter : IsEmpty UniversalBinaryPrinter := by
  refine ⟨fun V => ?_⟩
  obtain ⟨d, hd, hne⟩ := no_total_universal
    (fun e n => ((Encodable.decode e : Option BinaryProgram).bind fun p => V.output p n)) true
    (Computable.option_bind (Computable.decode.comp Computable.fst)
      (V.output_computable.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂)
  obtain ⟨c, -, k, hk⟩ := V.translates ⟨fun _ n => d n, hd.comp Computable.snd⟩
  have h := (hk []).2 (Encodable.encode (c []))
  exact hne (Encodable.encode (c [])) (by simpa using h.symm)

#print axioms Frozen2.isEmpty_universalBinaryPrinter

/-- Copied from `Challenge2b.lean`, without the line `deriving Encodable, DecidableEq, Repr`, which fails: the
theorems about complexity. -/
inductive ComplexityClaim where
  | sequence : Behaviour → ℕ → ComplexityClaim
  | observed : List Bool → ℕ → ComplexityClaim

/-- The claims about infinite sequences cannot be encoded by numbers, whatever instance is added: there are
uncountably many. Label: refutation (emptiness) of a specified definition. -/
theorem isEmpty_encodable_complexityClaim : IsEmpty (Encodable ComplexityClaim) := by
  refine ⟨fun h => ?_⟩
  have h2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  have hc : Countable ComplexityClaim := h.countable
  have hi : Function.Injective fun x : Behaviour => ComplexityClaim.sequence x 0 := fun x y e => by
    simpa using e
  have : Countable Behaviour := hi.countable
  have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 this
  exact absurd (h2 ▸ h1) (not_le.2 Cardinal.aleph0_lt_continuum)

#print axioms Frozen2.isEmpty_encodable_complexityClaim

/-- Copied from `Challenge2c.lean`: “The usual enumeration φ₀,φ₁,… of partial computable functions, with a
computable pairing code for two inputs.” (Appendix A.8) -/
structure PartialComputableIndexing where
  pairCode : ℕ × ℕ → ℕ
  pairCode_computable : Computable pairCode
  pairCode_injective : Function.Injective pairCode
  eval : ℕ × ℕ → Option ℕ
  eval_computable : Computable eval
  universal : ∀ f : ℕ → Option ℕ, Computable f →
    ∃ e, ∀ n, eval (e, n) = f n

/-- There is no enumeration of the partial computable functions in this sense, so `spec_15_W`, `spec_15_O` and
`spec_18d_O` speak of nothing. Label: refutation (emptiness) of a specified definition. -/
theorem isEmpty_partialComputableIndexing : IsEmpty PartialComputableIndexing := by
  refine ⟨fun E => ?_⟩
  obtain ⟨d, hd, hne⟩ := no_total_universal (fun e n => E.eval (e, n)) 0 E.eval_computable
  obtain ⟨e, he⟩ := E.universal d hd
  exact hne e (he e).symm

#print axioms Frozen2.isEmpty_partialComputableIndexing

/-- Copied from `Challenge3.lean`: “An oracle Turing functional computes an output from a finite prefix of an
oracle and an input.” (Appendix A.6; Proposition 18) -/
structure OracleTuringFunctional (Input Output : Type)
    [Primcodable Input] [Primcodable Output] where
  run : List ℕ × Input → Option Output
  computable_run : Computable run
  coherent : ∀ s t a b, (∃ u, t = s ++ u) →
    run (s, a) = some b → run (t, a) = some b

/-- Copied from `Challenge3b.lean`: “An oracle program is an index for a procedure that reads finite prefixes of
an oracle and may halt with output true.” (Appendix A.8; Proposition 18) -/
structure OracleProgramEnumeration where
  run : ℕ × List ℕ → Option Bool
  run_computable : Computable run
  coherent : ∀ e s t b, (∃ u, t = s ++ u) →
    run (e, s) = some b → run (e, t) = some b
  universal : ∀ Φ : OracleTuringFunctional Unit Bool,
    ∃ e, ∀ s, run (e, s) = Φ.run (s, ())

/-- There is no enumeration of the oracle programs in this sense, so `spec_22d` and `spec_22d_halting` speak of
nothing. Label: refutation (emptiness) of a specified definition. -/
theorem isEmpty_oracleProgramEnumeration : IsEmpty OracleProgramEnumeration := by
  refine ⟨fun E => ?_⟩
  obtain ⟨d, hd, hne⟩ := no_total_universal (fun e n => E.run (e, [n])) true
    (E.run_computable.comp (Computable.fst.pair
      (Computable.list_cons.comp Computable.snd (Computable.const []))))
  obtain ⟨e, he⟩ := E.universal
    { run := fun p => p.1.head?.bind d
      computable_run := Computable.option_bind (Primrec.list_head?.to_comp.comp Computable.fst)
        (hd.comp Computable.snd).to₂
      coherent := by
        rintro s t a b ⟨u, rfl⟩ h
        cases s with
        | nil => simp at h
        | cons x s => simpa using h }
  exact hne e (by simpa using (he [e]).symm)

#print axioms Frozen2.isEmpty_oracleProgramEnumeration

/-! ## Theorem 21(d) -/

/-- Copied from `Challenge2.lean`: “A hypothesis excludes every machine.” (Theorem 9 and Table 4, §B.12) -/
def ExcludesEveryMachine (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H → ¬ Computable ω

/-- Copied from `Challenge4b.lean`: “A judge verifies H with reliability p when Pω≥p on H and Pω≤1−p outside H.”
(Appendix A.6; Theorem 21, §B.21) -/
def VerifiesWithReliability (μ : Measure Behaviour) (J : RandomizedMethod)
    (H : Set Behaviour) (p : ℝ) : Prop :=
  (∀ ω, ω ∈ H → p ≤ ProbabilityOfYes μ J ω) ∧
  (∀ ω, ω ∉ H → ProbabilityOfYes μ J ω ≤ 1 - p)

/-- Copied from `Challenge4b.lean`: “A randomized judge for natural-number answers gives its verdict from the
finite answer prefix and fair coin sequence.” (Appendix A.6; Theorem 21(d), §B.21) -/
structure NatRandomizedMethod where
  verdict : List ℕ → Behaviour → Bool
  verdict_event : ∀ s b, MeasurableSet {r : Behaviour | verdict s r = b}

/-- Copied from `Challenge4b.lean`: “The event that a randomized natural-answer judge eventually settles on yes.”
(Appendix A.6; Theorem 21(d), §B.21) -/
def NatSettledYesEvent (J : NatRandomizedMethod) (y : NatBehaviour) : Set Behaviour :=
  {r | ∃ N, ∀ n, N ≤ n → J.verdict (natPrefix y n) r = true}

/-- Copied from `Challenge4b.lean`: “The probability that the randomized natural-answer judge settles on yes.”
(Appendix A.6; Theorem 21(d), §B.21) -/
def NatProbabilityOfYes (μ : Measure Behaviour) (J : NatRandomizedMethod)
    (y : NatBehaviour) : ℝ := (μ (NatSettledYesEvent J y)).toReal

/-- Copied from `Challenge4b.lean`: “A computable randomized judge computes each verdict from finite answer and
coin prefixes.” (Appendix A.6; Theorem 21(d), §B.21) -/
def ComputableNatRandomizedMethod (J : NatRandomizedMethod) : Prop :=
  ∃ vrun : List ℕ × List Bool → Option Bool,
    Computable vrun ∧
    (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b →
      vrun (s, v) = some b) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

/-- Copied from `Challenge4b.lean`: “A randomized natural-answer judge verifies H with reliability p.”
(Appendix A.6; Theorem 21(d), §B.21) -/
def NatVerifiesWithReliability (μ : Measure Behaviour) (J : NatRandomizedMethod)
    (H : Set NatBehaviour) (p : ℝ) : Prop :=
  (∀ y, y ∈ H → p ≤ NatProbabilityOfYes μ J y) ∧
  (∀ y, y ∉ H → NatProbabilityOfYes μ J y ≤ 1 - p)

/-- Copied from `Challenge4b.lean`: “A witness format is verifiable in the limit by a computable randomized judge
with reliability p>1/2.” (Theorem 21(d), §B.21) -/
def HasRandomizedNatLimitWitnessFormat (μ : Measure Behaviour)
    (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ J : NatRandomizedMethod, ∃ p : ℝ,
      1 / 2 < p ∧ ComputableNatRandomizedMethod J ∧
      NatVerifiesWithReliability μ J H p

/-- Copied from `Challenge4b.lean`: “A witness format is refutable with certainty by a computable randomized judge
with reliability p>1/2.” (Theorem 21(d), §B.21) -/
def HasRandomizedNatRefutableWitnessFormat (μ : Measure Behaviour)
    (f : ℕ → ℕ) : Prop :=
  ∃ Φ : TuringFunctional, ∃ H : Set NatBehaviour,
    IsWitnessFormat f Φ H ∧
    ∃ J : NatRandomizedMethod, ∃ p : ℝ,
      1 / 2 < p ∧ ComputableNatRandomizedMethod J ∧
      NatVerifiesWithReliability μ J Hᶜ p

/-- The statement of `spec_21d` is false. It replaces "refutable with certainty" in Theorem 9 and Corollary 10 by
"the complement is verified in the limit with reliability p". Counterexample: the hypothesis H3 of
Proposition 12 has one element, which is not computable, and its complement is verified in the limit by a computable
method without coins. Label: refutation of a specified statement (from Proposition 12, `prop12_H3_arith`). -/
theorem spec_21d_false : ¬ ∀ (μ : Measure Behaviour) (_hfair : IsFairCoinMeasure μ),
    (∀ H : Set Behaviour, H.Nonempty → ExcludesEveryMachine H →
      ((∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p) ∨
       (∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J Hᶜ p)) →
      Cardinal.continuum ≤ Cardinal.mk H) ∧
    (∀ H : Set Behaviour, H.Nonempty → ExcludesEveryMachine H →
      Cardinal.mk H < Cardinal.continuum →
      (¬ EffectivelyVerifiableInLimit H) ∧
      (¬ EffectivelyRefutableWithCertainty H) ∧
      (¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p) ∧
      (¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
        ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J Hᶜ p)) ∧
    (∀ f : ℕ → ℕ,
      (HasRandomizedNatRefutableWitnessFormat μ f ↔ Hyperarithmetical f) ∧
      (HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f)) ∧
    (∃ χ : Behaviour, ¬ Computable χ ∧
      ∃ J : RandomizedMethod, ComputableRandomizedMethod J ∧
        ∀ ω, ProbabilityOfYes μ J ω = 1 ↔ ω = χ) := by
  intro h
  obtain ⟨hex, -, hlim, -⟩ := Describability.prop12_H3_arith
  obtain ⟨M, hM, hMH⟩ := (Bridge.spec_effectivelyVerifiableInLimit_iff _).2 hlim
  have hc := (h _ Negative.fair).1 (Describability.CantorSpace.H3 Describability.Rpi)
    (Set.singleton_nonempty _) ((Bridge.spec_excludes_iff _).2 hex)
    (Or.inr ⟨1, by norm_num, Negative.judge M, ?_, ?_, ?_⟩)
  · rw [Describability.CantorSpace.H3, Cardinal.mk_singleton] at hc
    exact absurd (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum) (not_lt.2 hc)
  · exact ⟨fun _ => some 0, fun p => some (M p.1), Computable.const _,
      Computable.option_some.comp (hM.comp Computable.fst), fun _ _ _ _ _ hq => hq,
      fun _ _ _ _ _ hv => hv, fun _ _ => ⟨0, rfl⟩, fun _ _ => ⟨0, rfl⟩⟩
  · intro ω hω
    exact ((Negative.judge_prob M ω).1 ((hMH ω).1 hω)).ge
  · intro ω hω
    simpa using ((Negative.judge_prob M ω).2 fun hy => hω ((hMH ω).2 hy)).le

#print axioms Frozen2.spec_21d_false

end Frozen2
