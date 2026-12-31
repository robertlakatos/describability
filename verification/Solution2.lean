import Bridge2Diagram

/-!
# The specified statements of the first file of part two, proved

The statements are word for word those of `Challenge2.lean`; its definitions are copied in
`Bridge2.lean`. The proofs go through the bridges of `Bridge.lean` and `Bridge2Arith.lean` to the
theorems of the repository. For H4 the specification's derivability has all semantic validities as
axioms, so there the refutability is proved in `Bridge2Diagram.lean`, and only the last step of
“excludes every machine” (Rosser's argument) is the repository's theorem.
-/

open MeasureTheory
open scoped ENNReal
open Describability

/-- “For every non-empty hypothesis H that is verifiable with certainty there is a
computable sequence ω′ such that ω′ ∈ H.” (Theorem 1(a), §B.1) -/
theorem spec_1a (H : Set Behaviour) (hne : H.Nonempty)
    (hverify : ∃ M : Method, VerifiesWithCertainty M H) :
    ∃ ω, Computable ω ∧ ω ∈ H := by
  obtain ⟨M, hM⟩ := hverify
  obtain ⟨ω, h1, N, hN⟩ := Describability.CantorSpace.thm1a H
    ((Bridge.spec_verifiableWithCertainty_iff H).1 ⟨M, hM⟩) hne
  exact ⟨ω, Describability.CantorSpace.D_subset_K ⟨N, hN⟩, h1⟩

#print axioms spec_1a

/-- “Consequently the property K can be neither verified nor refuted with certainty.”
(Theorem 1(b), §B.1) -/
theorem spec_1b :
    (¬ ∃ M : Method, VerifiesWithCertainty M K) ∧
    (¬ ∃ M : Method, VerifiesWithCertainty M Kᶜ) := by
  rw [Bridge.spec_verifiableWithCertainty_iff, Bridge.spec_verifiableWithCertainty_iff]
  exact CantorSpace.thm1b

#print axioms spec_1b

/-- An arithmetic enumeration exists: the syntax is countable and effectively coded. -/
theorem nonempty_ArithmeticEnumeration : Nonempty ArithmeticEnumeration := by
  exact Bridge2.nonempty_enumeration

#print axioms nonempty_ArithmeticEnumeration

/-- “The set of indices of true Π₁ sentences is not decidable, but its complement
is enumerable.” (Lemma 11, §B.11) -/
theorem spec_11 (E : ArithmeticEnumeration) :
    ¬ DecidableSet (TruePiOneIndices E) ∧
      EnumerableSet (TruePiOneIndices E)ᶜ := by
  rw [Bridge2.spec_truePiOneIndices_eq, Bridge2.spec_decidableSet_iff]
  refine ⟨(Bridge2.pi1Of E).lemma11a, ?_⟩
  refine ⟨fun k => bif (Bridge2.pi1Of E).R k.unpair.1 k.unpair.2 then some k.unpair.1 else none,
    ?_, fun n => ?_⟩
  · exact (Primrec.cond ((Bridge2.pi1Of E).primrec_R.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.option_some.comp
      (Primrec.fst.comp Primrec.unpair)) (Primrec.const none)).to_comp
  · refine ((Bridge2.pi1Of E).lemma11b n).trans ⟨fun ⟨w, hw⟩ => ⟨Nat.pair n w, by simp [hw]⟩, ?_⟩
    rintro ⟨k, hk⟩
    cases h : (Bridge2.pi1Of E).R k.unpair.1 k.unpair.2 with
    | false => simp [h] at hk
    | true =>
      simp only [h, Bool.cond_true, Option.some.injEq] at hk
      exact ⟨k.unpair.2, hk ▸ h⟩

#print axioms spec_11

/-- “H1 excludes no machine; it is refutable with certainty and in the limit,
and verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H1 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H1 E) ∧
    EffectivelyRefutableWithCertainty (H1 E) ∧
    EffectivelyRefutableInLimit (H1 E) ∧
    EffectivelyVerifiableInLimit (H1 E) := by
  rw [EffectivelyRefutableInLimit, Bridge.spec_effectivelyVerifiableInLimit_iff,
    Bridge.spec_effectivelyVerifiableInLimit_iff, Bridge.spec_effectivelyRefutableWithCertainty_iff,
    Bridge2.spec_H1_eq]
  exact (Bridge2.pi1Of E).prop12_H1

#print axioms spec_12_H1

/-- “H2 excludes no machine; it is not refutable with certainty, is refutable in the
limit, and is not verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H2 (E : ArithmeticEnumeration) :
    ¬ ExcludesEveryMachine (H2 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H2 E) ∧
    EffectivelyRefutableInLimit (H2 E) ∧
    ¬ EffectivelyVerifiableInLimit (H2 E) := by
  rw [EffectivelyRefutableInLimit, Bridge.spec_effectivelyVerifiableInLimit_iff,
    Bridge.spec_effectivelyVerifiableInLimit_iff, Bridge.spec_effectivelyRefutableWithCertainty_iff,
    Bridge2.spec_H2_eq]
  exact (Bridge2.pi1Of E).prop12_H2

#print axioms spec_12_H2

/-- “H3 excludes every machine; it is not refutable with certainty, is refutable in the
limit, and is not verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H3 (E : ArithmeticEnumeration) :
    H3 E = {TruePiOneCharacteristic E} ∧
    ExcludesEveryMachine (H3 E) ∧
    ¬ EffectivelyRefutableWithCertainty (H3 E) ∧
    EffectivelyRefutableInLimit (H3 E) ∧
    ¬ EffectivelyVerifiableInLimit (H3 E) := by
  have hχ : ∀ n, TruePiOneCharacteristic E n = true ↔ TrueInNat (E.piOne n) := fun n => by
    simp [TruePiOneCharacteristic]
  refine ⟨?_, ?_⟩
  · ext ω
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      funext n
      exact Bool.eq_iff_iff.2 (((hχ n).trans ⟨h2 n, h1 n⟩).symm)
    · rintro rfl
      exact ⟨fun n h => (hχ n).1 h, fun n h => (hχ n).2 h⟩
  rw [EffectivelyRefutableInLimit, Bridge.spec_effectivelyVerifiableInLimit_iff,
    Bridge.spec_effectivelyVerifiableInLimit_iff, Bridge.spec_effectivelyRefutableWithCertainty_iff,
    Bridge2.spec_H3_eq]
  exact (Bridge2.pi1Of E).prop12_H3

#print axioms spec_12_H3

/-- “H4 excludes every machine; it is refutable with certainty, refutable in the
limit, and verifiable in the limit.” (Proposition 12, Table 4, §B.12) -/
theorem spec_12_H4 (E : ArithmeticEnumeration) :
    ExcludesEveryMachine (H4 E) ∧
    EffectivelyRefutableWithCertainty (H4 E) ∧
    EffectivelyRefutableInLimit (H4 E) ∧
    EffectivelyVerifiableInLimit (H4 E) := by
  have hr := Bridge2.H4_refutable E
  have hl := SentEnum.limit_of_surelyRefutable' ((Bridge.spec_effectivelyRefutableWithCertainty_iff _).1 hr)
  exact ⟨Bridge2.H4_excludesAll E, hr, (Bridge.spec_effectivelyVerifiableInLimit_iff _).2 hl.1,
    (Bridge.spec_effectivelyVerifiableInLimit_iff _).2 hl.2⟩

#print axioms spec_12_H4

/-- “H4 is nonempty.” (Proposition 12, §B.12) -/
theorem spec_12_nonempty (E : ArithmeticEnumeration) : (H4 E).Nonempty := by
  exact Bridge2.H4_nonempty E

#print axioms spec_12_nonempty
