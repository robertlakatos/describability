import Bridge2Diagram
import NegativeLemmas

/-!
# The definitions and hypotheses of `Challenge2.lean` say something

For every structure and every hypothesis that is a parameter of a statement of `Challenge2.lean`
there is an instance here, and for every definition an example that has the property and one that
does not. Unlike `NonVacuity.lean`, this file uses the bridges, because an enumeration of the
sentences of arithmetic has to be constructed.
-/

open MeasureTheory

namespace NonVacuity2

/-- The hypotheses of `spec_1a` can be satisfied: “the behaviour has a yes” is non-empty and
verifiable with certainty, and it does not contain every behaviour. -/
theorem hyp_spec_1a : ∃ H : Set Behaviour, H.Nonempty ∧ H ≠ Set.univ ∧
    ∃ M : Method, VerifiesWithCertainty M H := by
  refine ⟨{ω | ∃ n, ω n = true}, ⟨fun _ => true, 0, rfl⟩, fun h => ?_, fun l => l.any id, fun ω => ?_⟩
  · obtain ⟨n, hn⟩ := h.symm ▸ Set.mem_univ (fun _ : ℕ => false)
    exact Bool.noConfusion hn
  · simp only [boolPrefix, List.any_map, List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨n, h⟩ => ⟨n + 1, n, n.lt_succ_self, h⟩, fun ⟨_, n, _, h⟩ => ⟨n, h⟩⟩

#print axioms NonVacuity2.hyp_spec_1a

/-- The only structure that is a parameter of a statement has an instance. -/
theorem arithmeticEnumeration_nonempty : Nonempty ArithmeticEnumeration :=
  Bridge2.nonempty_enumeration

#print axioms NonVacuity2.arithmeticEnumeration_nonempty

/-- 0 = 0 is a true, bounded sentence. -/
def zeroEq : ArithFormula := .eq .zero .zero

/-- x₀ = 0 is a formula, but not a sentence. -/
def openEq : ArithFormula := .eq (.var 0) .zero

/-- Sentences and formulas that are not sentences. -/
theorem isArithSentence_examples : IsArithSentence zeroEq ∧ ¬ IsArithSentence openEq :=
  ⟨by simp [IsArithSentence, zeroEq, ArithFormula.freeVars, ArithTerm.freeVars],
    by simp [IsArithSentence, openEq, ArithFormula.freeVars, ArithTerm.freeVars]⟩

#print axioms NonVacuity2.isArithSentence_examples

/-- A true and a false sentence. -/
theorem trueInNat_examples : TrueInNat zeroEq ∧ ¬ TrueInNat (.neg zeroEq) :=
  ⟨rfl, fun h => h rfl⟩

#print axioms NonVacuity2.trueInNat_examples

/-- True arithmetic contains 0 = 0 and not its negation. -/
theorem arithmeticTruth_examples : zeroEq ∈ ArithmeticTruth ∧ ArithFormula.neg zeroEq ∉ ArithmeticTruth :=
  ⟨⟨isArithSentence_examples.1, rfl⟩, fun h => h.2 rfl⟩

#print axioms NonVacuity2.arithmeticTruth_examples

/-- Something is valid in every structure; x₀ = 0 and 0 < S0 are not. -/
theorem arithLogicalValidity_examples : ArithLogicalValidity zeroEq ∧ ¬ ArithLogicalValidity openEq ∧
    ¬ ArithLogicalValidity (.lt .zero (.succ .zero)) :=
  ⟨fun _ _ => rfl, fun h => Nat.one_ne_zero (h standardArithmetic fun _ => (1 : ℕ)),
    fun h => h ⟨Unit, ⟨()⟩, (), id, fun _ _ => (), fun _ _ => (), fun _ _ => False⟩ fun _ => ()⟩

#print axioms NonVacuity2.arithLogicalValidity_examples

/-- PA derives something and is consistent; the theory with ¬ 0 = 0 is not. -/
theorem syntacticallyConsistent_examples : ArithDerivable ∅ zeroEq ∧ SyntacticallyConsistent ∅ ∧
    ¬ SyntacticallyConsistent {.neg zeroEq} :=
  ⟨.logicalAxiom fun _ _ => rfl, fun h => Bridge2.derivable_sound Bridge2.modelsPA_std
    (T := ∅) (by simp) h (fun _ => (0 : ℕ)) rfl, fun h => h (.assumption rfl)⟩

#print axioms NonVacuity2.syntacticallyConsistent_examples

/-- The elementary axioms are among the axioms of PA, and there are such axioms. -/
theorem elementaryArithmeticAxioms_examples :
    ElementaryArithmeticAxioms.Nonempty ∧ ElementaryArithmeticAxioms ⊆ PA := by
  refine ⟨⟨_, Or.inl ⟨0, rfl⟩⟩, fun φ h => ?_⟩
  rcases h with h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))

#print axioms NonVacuity2.elementaryArithmeticAxioms_examples

/-- Not everything is an axiom of PA. -/
theorem PA_examples : PA.Nonempty ∧ ArithFormula.neg zeroEq ∉ PA :=
  ⟨⟨_, Or.inl ⟨0, rfl⟩⟩, fun h => syntacticallyConsistent_examples.2.1 (.paAxiom h)⟩

#print axioms NonVacuity2.PA_examples

/-- ∃x₀ x₀ = 0: a quantifier without a bound. -/
def unbounded : ArithFormula := .exists 0 openEq

/-- Quantifier-free, bounded and Π₁ formulas, and formulas that are not. -/
theorem formulaClasses_examples : IsQuantifierFree zeroEq ∧ ¬ IsQuantifierFree unbounded ∧
    IsBoundedFormula zeroEq ∧ ¬ IsBoundedFormula unbounded ∧
    IsPiOneFormula zeroEq ∧ ¬ IsPiOneFormula unbounded :=
  ⟨.eq _ _, (nomatch ·), .eq _ _, (nomatch ·), .bounded (.eq _ _), fun h => by
    cases h with | bounded h => exact nomatch h⟩

#print axioms NonVacuity2.formulaClasses_examples

/-- The complement of the set of indices of true Π₁ sentences is recursively enumerable. -/
theorem compl_re (E : ArithmeticEnumeration) : REPred fun n => n ∉ TruePiOneIndices E := by
  have h : Partrec fun n : ℕ => Nat.rfind fun x => (Part.some ((Bridge2.pi1Of E).R n x) : Part Bool) :=
    Partrec.rfind (Bridge2.pi1Of E).primrec_R.to_comp.partrec₂
  refine h.dom_re.of_eq fun n => ?_
  rw [Bridge2.spec_truePiOneIndices_eq]
  exact Iff.trans (Nat.rfind_dom.trans ⟨fun ⟨x, hx, _⟩ => ⟨x, (Part.mem_some_iff.1 hx).symm⟩,
    fun ⟨x, hx⟩ => ⟨x, Part.mem_some_iff.2 hx.symm, fun _ => trivial⟩⟩)
    ((Bridge2.pi1Of E).lemma11b n).symm

#print axioms NonVacuity2.compl_re

/-- A decidable set, and an enumerable one that is not decidable, and one that is not enumerable. -/
theorem decidable_enumerable_examples : DecidableSet ∅ ∧
    (∃ S, EnumerableSet S ∧ ¬ DecidableSet S) ∧ ∃ S, ¬ EnumerableSet S := by
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  have hn : ¬ ComputablePred (· ∈ TruePiOneIndices E) := by
    rw [Bridge2.spec_truePiOneIndices_eq]; exact (Bridge2.pi1Of E).lemma11a
  refine ⟨⟨fun _ => false, Computable.const _, by simp⟩,
    ⟨_, (Bridge2.spec_enumerableSet_iff (TruePiOneIndices E)ᶜ).2 (compl_re E), fun h => ?_⟩,
    _, fun h => hn (ComputablePred.computable_iff_re_compl_re'.2
      ⟨(Bridge2.spec_enumerableSet_iff (TruePiOneIndices E)).1 h, compl_re E⟩)⟩
  exact hn (((Bridge2.spec_decidableSet_iff _).1 h).not.of_eq fun n => not_not)

#print axioms NonVacuity2.decidable_enumerable_examples

variable (E : ArithmeticEnumeration)

/-- Some of the enumerated Π₁ sentences are true and some are false. -/
theorem truePiOneIndices_examples : (TruePiOneIndices E).Nonempty ∧ (TruePiOneIndices E)ᶜ.Nonempty := by
  obtain ⟨n, hn⟩ := E.piOne_complete zeroEq isArithSentence_examples.1 (.bounded (.eq _ _))
  obtain ⟨m, hm⟩ := E.piOne_complete (.neg zeroEq) isArithSentence_examples.1
    (.bounded (.neg (.eq _ _)))
  refine ⟨⟨n, ?_⟩, m, fun h => ?_⟩
  · rw [TruePiOneIndices, Set.mem_ofPred_eq, hn]; rfl
  · rw [TruePiOneIndices, Set.mem_ofPred_eq, hm] at h; exact h rfl

#print axioms NonVacuity2.truePiOneIndices_examples

/-- H1 and H2 have elements and do not contain every behaviour. -/
theorem H1_H2_examples : (H1 E).Nonempty ∧ (H1 E)ᶜ.Nonempty ∧ (H2 E).Nonempty ∧ (H2 E)ᶜ.Nonempty := by
  obtain ⟨⟨n, hn⟩, m, hm⟩ := truePiOneIndices_examples E
  exact ⟨⟨fun _ => false, fun _ h => Bool.noConfusion h⟩, ⟨fun _ => true, fun h => hm (h m rfl)⟩,
    ⟨fun _ => true, fun _ _ => rfl⟩, ⟨fun _ => false, fun h => Bool.noConfusion (h n hn)⟩⟩

#print axioms NonVacuity2.H1_H2_examples

/-- H3 has an element and does not contain every behaviour. -/
theorem H3_examples : (H3 E).Nonempty ∧ (H3 E)ᶜ.Nonempty :=
  ⟨⟨TruePiOneCharacteristic E, fun n h => by simpa [TruePiOneCharacteristic] using h,
    fun n h => by simpa [TruePiOneCharacteristic] using h⟩,
    (H1_H2_examples E).2.1.mono (Set.compl_subset_compl.2 Set.inter_subset_left)⟩

#print axioms NonVacuity2.H3_examples

/-- H4 has an element, and the behaviour that asserts nothing is not one. -/
theorem H4_examples : (H4 E).Nonempty ∧ (fun _ => false) ∉ H4 E := by
  refine ⟨Bridge2.H4_nonempty E, fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := PA_examples.1
  obtain ⟨n, hn, -⟩ := h.1 hφ
  exact Bool.noConfusion hn

#print axioms NonVacuity2.H4_examples

/-- A hypothesis that excludes every machine and one that does not; one that is effectively
refutable in the limit and one that is not. -/
theorem limit_examples :
    (∃ H, ExcludesEveryMachine H ∧ H.Nonempty) ∧ ¬ ExcludesEveryMachine Set.univ ∧
      (∃ H, EffectivelyRefutableInLimit H) ∧ ∃ H, ¬ EffectivelyRefutableInLimit H := by
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  exact ⟨⟨_, Bridge2.H4_excludesAll E, Bridge2.H4_nonempty E⟩,
    fun h => h (fun _ => false) trivial (Computable.const _),
    ⟨Set.univ, fun _ => false, Computable.const _, fun ω => ⟨fun h => absurd trivial h,
      fun ⟨N, h⟩ => Bool.noConfusion (h N le_rfl)⟩⟩,
    ⟨Kᶜ, fun h => Negative.not_eff_K (by rwa [EffectivelyRefutableInLimit, compl_compl] at h)⟩⟩

#print axioms NonVacuity2.limit_examples

end NonVacuity2
