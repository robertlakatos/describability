import NonVacuity6a

/-! Deliberately wrong variant of `spec_18c_limit`: verifiable with certainty in place of “in the limit”. The variant is
false (`Negative6a.n02_spec_18c_limit`), and Comparator must reject it. -/

open Describability Describability.Oracle

/-- Wrong on purpose. -/
theorem Part6.spec_18c_limit (x : NatBehaviour) (χ : Behaviour) :
    RelVerifiesWithCertainty x {χ} ↔ OracleComputableFrom x χ := by
  sorry

/-- The variant is false: after finitely many answers “no” … “no” the next one can still be “yes”. -/
theorem Negative6a.n02_spec_18c_limit : ¬ type_of% @Part6.spec_18c_limit := by
  intro h
  obtain ⟨M, -, hM⟩ := (h (fun _ => 0) fun _ => false).2
    ((Bridge3.oracleComputableFrom_iff _ _).2 (RecFn.of_computable _ (Computable.const false)))
  obtain ⟨n, hn⟩ := (hM _).1 rfl
  have h1 : boolPrefix (fun i => decide (n ≤ i)) n = boolPrefix (fun _ => false) n := by
    refine List.map_congr_left fun i hi => ?_
    simpa using hi
  have h2 := (hM fun i => decide (n ≤ i)).2 ⟨n, by rw [h1]; exact hn⟩
  simpa using congrFun (Set.mem_singleton_iff.1 h2) n

#print axioms Negative6a.n02_spec_18c_limit
