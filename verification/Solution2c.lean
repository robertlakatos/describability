import Bridge2cReindex

/-!
# The specified statements of `Challenge2c.lean`, proved

The statements are word for word those of `Challenge2c.lean`; its definitions are copied in
`Bridge2c.lean`. Proposition 13 goes through `Bridge2cProofs.lean` and `Bridge2cReindex.lean`,
Theorem 14 through the format bridges of `Bridge.lean`.

Two statements of the specification have no solution here: `spec_15_W` and `spec_15_O` speak about
every `PartialComputableIndexing`, and no such object exists (`NonVacuity2c.lean`), so they would be
proved without saying anything about W or O. The repository's own Corollary 15 is compared with the
paper in `PaperA8.lean`.
-/

open MeasureTheory
open scoped ENNReal
open Describability

/-- “The canonical Tarski behaviour belongs to H5.” (Proposition 13, §B.13) -/
theorem spec_13_element (E : ArithmeticEnumeration) :
    H5 E = {CanonicalTarskiBehaviour E} := by
  exact Bridge2c.spec_H5_eq E

#print axioms spec_13_element

/-- “H5 excludes every machine.” (Proposition 13, §B.13) -/
theorem spec_13_excludes (E : ArithmeticEnumeration) :
    ∀ y, y ∈ H5 E → ¬ Computable y := by
  exact Bridge2c.excludes E

#print axioms spec_13_excludes

/-- “H5 is effectively refutable with certainty.” (Proposition 13, §B.13) -/
theorem spec_13_refutable (E : ArithmeticEnumeration) :
    EffectivelyRefutableNatWithCertainty (H5 E) := by
  exact Bridge2c.refutable E

#print axioms spec_13_refutable

/-- “χ_TA has a witness format whose hypothesis is H5.” (Proposition 13, §B.13) -/
theorem spec_13_format (E : ArithmeticEnumeration) :
    ∃ Φ : TuringFunctional,
      IsWitnessFormat (TrueArithmeticCharacteristic E) Φ (H5 E) ∧
      EffectivelyRefutableNatWithCertainty (H5 E) := by
  exact Bridge2c.trueArithmetic_format E

#print axioms spec_13_format

/-- “If f is hyperarithmetical, it has a witness format whose H is effectively
refutable with certainty.” (Theorem 14(a), §B.14) -/
theorem spec_14a (f : ℕ → ℕ) (hf : Hyperarithmetical f) :
    HasEffectiveNatRefutableWitnessFormat f := by
  exact (Bridge2c.spec_refutableFormat_iff f).2 hf

#print axioms spec_14a

/-- “If f is not hyperarithmetical, it has no parameter-free Σ¹₁ witness format;
in particular, no effective refutation-with-certainty or limit-verification format.”
(Theorem 14(b), §B.14) -/
theorem spec_14b (f : ℕ → ℕ) (hf : ¬ Hyperarithmetical f) :
    (¬ ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
        IsWitnessFormat f Φ H ∧ Sigma11NatClass H) ∧
    ¬ HasEffectiveNatRefutableWitnessFormat f ∧
    ¬ HasEffectiveNatLimitWitnessFormat f := by
  exact ⟨fun h => hf ((Bridge2c.spec_sigma11Format_iff f).1 h),
    fun h => hf ((Bridge2c.spec_refutableFormat_iff f).1 h),
    fun h => hf ((Bridge2c.spec_limitFormat_iff f).1 h)⟩

#print axioms spec_14b

/-- “A witness format is effectively refutable with certainty exactly when it is
effectively verifiable in the limit.” (Theorem 14, §B.14) -/
theorem spec_14_limit (f : ℕ → ℕ) :
    HasEffectiveNatRefutableWitnessFormat f ↔ HasEffectiveNatLimitWitnessFormat f := by
  exact (Bridge2c.spec_refutableFormat_iff f).trans (Bridge2c.spec_limitFormat_iff f).symm

#print axioms spec_14_limit

/-- “A witness format with a parameter-free Σ¹₁ hypothesis exists exactly for
hyperarithmetical f.” (Theorem 14, §B.14) -/
theorem spec_14_sigma (f : ℕ → ℕ) :
    HasSigma11NatWitnessFormat f ↔ Hyperarithmetical f := by
  exact Bridge2c.spec_sigma11Format_iff f

#print axioms spec_14_sigma
