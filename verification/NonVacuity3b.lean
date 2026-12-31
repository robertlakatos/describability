import Bridge3bProofs
import NonVacuity2c

/-!
# The definitions and hypotheses of `Challenge3b.lean` say something, with one exception

The exception is `OracleProgramEnumeration`: it asks for a *total* computable function that agrees,
prefix by prefix, with every oracle functional into `Bool`, and diagonalisation shows that there is
none. So the notions built on it (`OracleProgramHalts`, `OracleJump`, `IsHighOracle`) are never
applied to anything, and the statements of `Challenge4c.lean` (`spec_22d`, `spec_22d_halting`) are true
for an empty reason. `spec_18d_O` is empty because there is no `PartialComputableIndexing`
(`NonVacuity2c.lean`).
-/

open Describability

namespace NonVacuity3b

/-- There is no `OracleProgramEnumeration`: the functional that reads e from the first place of the
oracle and changes the answer of program e on the prefix [e] has no index. -/
theorem oracleProgramEnumeration_isEmpty : IsEmpty OracleProgramEnumeration := by
  refine ⟨fun E => ?_⟩
  let g : ℕ → Bool := fun e => !decide (E.run (e, [e]) = some true)
  have hg : Computable g := (Primrec.dom_bool _).to_comp.comp (Primrec.eq.decide.to_comp.comp
    (E.run_computable.comp (Computable.pair Computable.id
      (Computable.list_cons.comp Computable.id (Computable.const [])))) (Computable.const _))
  obtain ⟨e, he⟩ := E.universal ⟨fun p => p.1.head?.map g,
    Computable.option_map (Primrec.list_head?.to_comp.comp Computable.fst)
      (hg.comp Computable.snd).to₂, by
    rintro (_ | ⟨a, s⟩) _ _ b ⟨u, rfl⟩ h
    · simp at h
    · simpa using h⟩
  have h : E.run (e, [e]) = some (!decide (E.run (e, [e]) = some true)) := he [e]
  by_cases h0 : E.run (e, [e]) = some true
  · simp [h0] at h
  · simp [h0] at h

#print axioms NonVacuity3b.oracleProgramEnumeration_isEmpty

/-- Every statement about all enumerations of oracle programs holds, whatever it says. `spec_22d`
and `spec_22d_halting` have this form. -/
theorem all_enumerations (P : OracleProgramEnumeration → Prop) (E : OracleProgramEnumeration) : P E :=
  (oracleProgramEnumeration_isEmpty.false E).elim

#print axioms NonVacuity3b.all_enumerations

/-- For every oracle there is a refutable class, H5, and a class that is not refutable: “the value 1
occurs”. -/
theorem relNatRefutable_examples (E : ArithmeticEnumeration) (x : NatBehaviour) :
    RelNatRefutableWithCertainty x (H5 E) ∧
      ¬ RelNatRefutableWithCertainty x {y | ∃ n, y n = 1} := by
  refine ⟨Bridge3b.relNatRefutable_H5 E x, fun ⟨M, _, h⟩ => ?_⟩
  obtain ⟨n, hn⟩ := (h fun _ => 0).1 (by simp)
  refine (h fun k => if k = n then 1 else 0).2 ⟨n, ?_⟩ ⟨n, ite_eq_left rfl⟩
  rw [← hn]
  exact congrArg M (List.map_congr_left fun k hk => ite_eq_right (List.mem_range.1 hk).ne)

#print axioms NonVacuity3b.relNatRefutable_examples

/-- Memory formats of both kinds exist for some function, also for one that is not computable, and do
not exist for some function. -/
theorem memoryFormats_examples :
    (∃ f, ¬ Computable f ∧ HasMemoryRefutableWitnessFormat f ∧ HasMemoryLimitWitnessFormat f) ∧
    ∃ f, ¬ HasMemoryRefutableWitnessFormat f ∧ ¬ HasMemoryLimitWitnessFormat f := by
  obtain ⟨f, hf, hc⟩ := NonVacuity2c.hyp_spec_14a
  obtain ⟨g, hg⟩ := NonVacuity2c.hyp_spec_14b
  exact ⟨⟨f, hc, (Bridge3b.spec_memoryRefutable_iff f).2 hf, (Bridge3b.spec_memoryLimit_iff f).2 hf⟩,
    g, fun h => hg ((Bridge3b.spec_memoryRefutable_iff g).1 h), fun h => hg ((Bridge3b.spec_memoryLimit_iff g).1 h)⟩

#print axioms NonVacuity3b.memoryFormats_examples

end NonVacuity3b
