import Bridge2cReindex
import NonVacuity2

/-!
# The definitions and hypotheses of `Challenge2c.lean` say something, with one exception

The exception is `PartialComputableIndexing`: it asks for a *total* computable evaluation function
that is universal for the total computable functions into `Option ℕ`, and diagonalisation shows that
there is none. So every statement about all such indexings is true for an empty reason:
`spec_15_W`, `spec_15_O` and, in `Challenge3b.lean`, `spec_18d_O`. For all other parameters and
hypotheses there is an instance here, and for the definitions an example that has the property and
one that does not.
-/

open Describability

namespace NonVacuity2c

/-! ## The empty structure -/

/-- There is no `PartialComputableIndexing`: the function that changes the answer on the diagonal is
computable, but it has no index. -/
theorem partialComputableIndexing_isEmpty : IsEmpty PartialComputableIndexing := by
  refine ⟨fun E => ?_⟩
  have hf : Computable fun n => bif decide (E.eval (n, n) = some 0) then some 1 else some 0 :=
    Computable.cond (Primrec.eq.decide.to_comp.comp
      (E.eval_computable.comp (Computable.pair Computable.id Computable.id)) (Computable.const _))
      (Computable.const _) (Computable.const _)
  obtain ⟨e, he⟩ := E.universal _ hf
  have h := he e
  by_cases h0 : E.eval (e, e) = some 0
  · simp [h0] at h
  · simp [h0] at h

#print axioms NonVacuity2c.partialComputableIndexing_isEmpty

/-- Every statement about all indexings holds, whatever it says. `spec_15_W`, `spec_15_O` and
`spec_18d_O` have this form. -/
theorem all_indexings (P : PartialComputableIndexing → Prop) (E : PartialComputableIndexing) : P E :=
  (partialComputableIndexing_isEmpty.false E).elim

#print axioms NonVacuity2c.all_indexings

/-! ## Notions of Corollary 15 that do not depend on an indexing -/

/-- A Π¹₁ set and a set that is not Π¹₁: Kleene's O of the repository and its complement. -/
theorem pi11Definable_examples : Pi11Definable Describability.KleeneO ∧
    ¬ Pi11Definable Describability.KleeneOᶜ := by
  refine ⟨(Bridge.spec_sigma11_iff _).2 Hyper.pi11_O, fun h => ?_⟩
  rw [Pi11Definable, compl_compl, Bridge.spec_sigma11_iff] at h
  exact not_sigma11_O h

#print axioms NonVacuity2c.pi11Definable_examples

/-- Every set reduces to itself, and ℕ does not reduce to the empty set. -/
theorem computableManyOneReduces_examples (A : Set ℕ) : ComputableManyOneReduces A A ∧
    ¬ ComputableManyOneReduces Set.univ ∅ :=
  ⟨⟨id, Computable.id, fun _ => Iff.rfl⟩, fun ⟨_, _, h⟩ => (h 0).1 trivial⟩

#print axioms NonVacuity2c.computableManyOneReduces_examples

/-- The repository's W and O are Π¹₁-complete in the sense of the specification; ∅ is not. -/
theorem pi11Complete_examples : Pi11Complete Describability.W ∧ Pi11Complete Describability.KleeneO ∧
    ¬ Pi11Complete ∅ := by
  refine ⟨⟨(Bridge.spec_sigma11_iff _).2 Hyper.pi11_W, fun B hB =>
      Hyper.pi11_complete_W.2 B ((Bridge.spec_sigma11_iff _).1 hB)⟩,
    ⟨pi11Definable_examples.1, fun B hB =>
      Hyper.pi11_complete_O.2 B ((Bridge.spec_sigma11_iff _).1 hB)⟩, fun h => ?_⟩
  refine (computableManyOneReduces_examples ∅).2 (h.2 Set.univ ⟨fun _ => false, Computable.const _, ?_⟩)
  exact fun a => iff_of_false (fun h => h trivial) fun ⟨_, h⟩ => Bool.noConfusion (h 0)

#print axioms NonVacuity2c.pi11Complete_examples

/-- The characteristic function has the values 1 and 0. -/
theorem setCharacteristic_examples : SetCharacteristic {0} 0 = 1 ∧ SetCharacteristic {0} 1 = 0 := by
  simp [SetCharacteristic]

#print axioms NonVacuity2c.setCharacteristic_examples

/-! ## H5 -/

/-- An entry that is a code of a pair, and one that is not. -/
theorem tarskiEntry_examples : TarskiEntry (fun _ => Encodable.encode (true, 5)) 0 = (true, 5) ∧
    TarskiEntry (fun _ => Nat.pair 2 7) 0 = (false, 0) := by
  constructor
  · simp [TarskiEntry]
  · simp [TarskiEntry, Encodable.decode_prod_val, Encodable.decode_ge_two]

#print axioms NonVacuity2c.tarskiEntry_examples

variable (E : ArithmeticEnumeration)

/-- The enumeration contains a true and a false sentence, with truth bits 1 and 0. -/
theorem truthBit_examples : (∃ n, TarskiTruthBit E n = true) ∧ ∃ n, TarskiTruthBit E n = false := by
  obtain ⟨n, hn⟩ := E.sentence_complete NonVacuity2.zeroEq NonVacuity2.isArithSentence_examples.1
  obtain ⟨m, hm⟩ := E.sentence_complete (.neg NonVacuity2.zeroEq)
    NonVacuity2.isArithSentence_examples.1
  exact ⟨⟨n, by rw [Bridge2c.bit_iff, hn]; exact NonVacuity2.trueInNat_examples.1⟩,
    ⟨m, by rw [Bridge2c.bit_false_iff, hm]; exact NonVacuity2.trueInNat_examples.2⟩⟩

#print axioms NonVacuity2c.truthBit_examples

/-- The characteristic function of true arithmetic has the values 1 and 0. -/
theorem trueArithmeticCharacteristic_examples :
    (∃ n, TrueArithmeticCharacteristic E n = 1) ∧ ∃ n, TrueArithmeticCharacteristic E n = 0 := by
  obtain ⟨⟨n, hn⟩, m, hm⟩ := truthBit_examples E
  exact ⟨⟨n, ite_eq_left ((Bridge2c.bit_iff E n).1 hn)⟩,
    ⟨m, ite_eq_right ((Bridge2c.bit_false_iff E m).1 hm)⟩⟩

#print axioms NonVacuity2c.trueArithmeticCharacteristic_examples

/-- The sentence ∃x₀ ¬(x₀ = 0). -/
def someNonzero : ArithFormula := .exists 0 (.neg (.eq (.var 0) .zero))

/-- The least witness of ∃x₀ ¬(x₀ = 0) is 1, and that of 0 = 0 is 0. -/
theorem leastWitness_examples : (∃ n, E.sentence n = someNonzero ∧ TarskiLeastWitness E n = 1) ∧
    ∃ n, E.sentence n = NonVacuity2.zeroEq ∧ TarskiLeastWitness E n = 0 := by
  classical
  obtain ⟨n, hn⟩ := E.sentence_complete someNonzero (by
    simp [IsArithSentence, someNonzero, ArithFormula.freeVars, ArithTerm.freeVars])
  obtain ⟨m, hm⟩ := E.sentence_complete NonVacuity2.zeroEq NonVacuity2.isArithSentence_examples.1
  refine ⟨⟨n, hn, ?_⟩, m, hm, by simp only [TarskiLeastWitness, hm, NonVacuity2.zeroEq]⟩
  have key : ∀ k, TrueInNat (ArithFormula.subst (.neg (.eq (.var 0) .zero)) 0 (arithNumeral k)) ↔
      k ≠ 0 := fun k => not_congr <| by
    change (arithNumeral k).eval standardArithmetic (fun _ => Nat.zero) = _ ↔ _
    rw [Bridge2c.eval_numeral]; rfl
  have hex : ∃ k, TrueInNat (ArithFormula.subst (.neg (.eq (.var 0) .zero)) 0 (arithNumeral k)) :=
    ⟨1, (key 1).2 one_ne_zero⟩
  simp only [TarskiLeastWitness, hn, someNonzero]
  rw [dite_eq_left hex, Nat.find_eq_iff]
  exact ⟨(key 1).2 one_ne_zero, fun k hk => by rw [key]; omega⟩

#print axioms NonVacuity2c.leastWitness_examples

/-- H5 has an element, and the constant answer 0 violates one of its clauses. -/
theorem H5_examples : (H5 E).Nonempty ∧ (∃ n, ¬ TarskiClause E (fun _ => 0) n) ∧
    (fun _ => 0) ∉ H5 E := by
  have h : (fun _ => 0) ∉ H5 E := fun h => Bridge2c.excludes E _ h (Computable.const 0)
  exact ⟨⟨_, Bridge2c.canonical_mem E⟩, not_forall.1 h, h⟩

#print axioms NonVacuity2c.H5_examples

/-- No method, computable or not, refutes the complement of H5 with certainty: H5 would contain a
behaviour that is 0 from some point on, and such a behaviour is computable. -/
theorem compl_H5_not_refutable :
    ¬ ∃ M : NatMethod, ∀ y, y ∉ (H5 E)ᶜ ↔ ∃ n, M (natPrefix y n) = true := by
  rintro ⟨M, h⟩
  obtain ⟨n, hn⟩ := (h _).1 (Set.notMem_compl_iff.2 (Bridge2c.canonical_mem E))
  let l := natPrefix (CanonicalTarskiBehaviour E) n
  have hc : Computable fun k => l.getD k 0 :=
    ((Primrec.list_getD 0).comp (Primrec.const l) Primrec.id).to_comp
  have hl : natPrefix (fun k => l.getD k 0) n = l :=
    List.map_congr_left fun k hk => Bridge2c.getD_natPrefix _ (List.mem_range.1 hk)
  exact Bridge2c.excludes E _ (Set.notMem_compl_iff.1 ((h _).2 ⟨n, by rw [hl]; exact hn⟩)) hc

#print axioms NonVacuity2c.compl_H5_not_refutable

/-! ## Theorem 14 -/

/-- The functional that returns the oracle itself. -/
def readOff : TuringFunctional where
  run p := p.1[p.2]?
  computable_run := Primrec.list_getElem?.to_comp
  coherent := by
    rintro s _ n a ⟨u, rfl⟩ h
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h

/-- {f} is a witness format of f. -/
theorem singleton_format (f : ℕ → ℕ) : IsWitnessFormat f readOff {f} := by
  refine ⟨⟨f, rfl⟩, ?_⟩
  rintro _ rfl n
  exact ⟨n + 1, by simp [readOff, natPrefix]⟩

#print axioms NonVacuity2c.singleton_format

/-- The hypothesis of `spec_14a` can be satisfied, also by a function that is not computable: the
characteristic function of true arithmetic. -/
theorem hyp_spec_14a : ∃ f, Hyperarithmetical f ∧ ¬ Computable f := by
  classical
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  obtain ⟨Φ, h⟩ := Bridge2c.trueArithmetic_format E
  refine ⟨_, (Bridge2c.spec_refutableFormat_iff _).1 ⟨Φ, H5 E, h⟩, fun hc => ?_⟩
  refine chiTA_not_computable ((Computable.cond SentEnum.primrec_cb0.to_comp
    (Primrec.eq.decide.to_comp.comp (hc.comp (Bridge2c.computable_index E)) (Computable.const 1))
    (Computable.const false)).of_eq fun m => ?_)
  by_cases hm : (fm m).ClosedBelow 0
  · have hu : Bridge2.un (E.sentence (Bridge2c.index E m)) = fm m := by
      rw [← Formula.dec_enc (Bridge2.un _)]
      exact congrArg Formula.dec (Bridge2c.code_index E hm)
    have ht := Bridge2.spec_trueInNat_iff (E.sentence (Bridge2c.index E m))
    rw [hu] at ht
    rw [(Formula.cb_iff 0 _).2 hm, Bool.cond_true, Bool.eq_iff_iff, decide_eq_true_iff, chiTA,
      decide_eq_true_iff, TrueArithmeticCharacteristic]
    by_cases h' : TrueInNat (E.sentence (Bridge2c.index E m))
    · rw [ite_eq_left h']; exact iff_of_true rfl ⟨hm, ht.1 h'⟩
    · rw [ite_eq_right h']; exact iff_of_false zero_ne_one fun h => h' (ht.2 h.2)
  · rw [Bool.eq_false_iff.2 fun h' => hm ((Formula.cb_iff 0 _).1 h')]
    simp [chiTA, hm]

#print axioms NonVacuity2c.hyp_spec_14a

/-- The hypothesis of `spec_14b` can be satisfied. -/
theorem hyp_spec_14b : ∃ f, ¬ Hyperarithmetical f := Negative.exists_not_hyp

#print axioms NonVacuity2c.hyp_spec_14b

/-- Every kind of format exists for some function and does not exist for some function. -/
theorem formats_examples :
    (∃ f, HasEffectiveNatRefutableWitnessFormat f ∧ HasEffectiveNatLimitWitnessFormat f ∧
      HasSigma11NatWitnessFormat f) ∧
    ∃ f, ¬ HasEffectiveNatRefutableWitnessFormat f ∧ ¬ HasEffectiveNatLimitWitnessFormat f ∧
      ¬ HasSigma11NatWitnessFormat f := by
  obtain ⟨f, hf, -⟩ := hyp_spec_14a
  obtain ⟨g, hg⟩ := hyp_spec_14b
  exact ⟨⟨f, (Bridge2c.spec_refutableFormat_iff f).2 hf, (Bridge2c.spec_limitFormat_iff f).2 hf,
    (Bridge2c.spec_sigma11Format_iff f).2 hf⟩,
    g, fun h => hg ((Bridge2c.spec_refutableFormat_iff g).1 h),
    fun h => hg ((Bridge2c.spec_limitFormat_iff g).1 h),
    fun h => hg ((Bridge2c.spec_sigma11Format_iff g).1 h)⟩

#print axioms NonVacuity2c.formats_examples

/-- H5 is a Σ¹₁ class; {f} is not if f is not hyperarithmetical. -/
theorem sigma11NatClass_examples : Sigma11NatClass (H5 E) ∧ ∃ H, ¬ Sigma11NatClass H := by
  obtain ⟨f, hf⟩ := hyp_spec_14b
  exact ⟨(Bridge2c.spec_sigma11NatClass_iff _).2 (sigma11Cl_of_refutable
    ((Bridge.spec_effectivelyRefutableNat_iff _).1 (Bridge2c.refutable E))),
    {f}, fun h => hf ((Bridge2c.spec_sigma11Format_iff f).1 ⟨readOff, {f}, singleton_format f, h⟩)⟩

#print axioms NonVacuity2c.sigma11NatClass_examples

end NonVacuity2c
