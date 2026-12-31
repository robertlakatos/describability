import Bridge3bProofs
import NonVacuity2c

/-!
# The definitions and hypotheses of `Challenge3b.lean` say something

For the definitions there is an example that has the property and one that does not.
-/

open Describability

namespace NonVacuity3b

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
