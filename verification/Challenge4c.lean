import Challenge4b

/-! The two remaining statements from Theorem 22(d). The jump coding is supplied
    through the universal oracle-program enumeration introduced in Challenge3b. -/

/-- “K is verifiable in the limit by a method computable from x exactly if x is
high, that is, x′≥ₜ∅″.” (Theorem 22(d), §B.22) -/
theorem spec_22d (E : OracleProgramEnumeration) (x : NatBehaviour) :
    RelVerifiesInLimit x K ↔ IsHighOracle E x := by
  sorry

/-- “The halting problem is an example of a high oracle.” (Theorem 22(d), §B.22) -/
theorem spec_22d_halting (E : OracleProgramEnumeration) :
    IsHighOracle E (OracleJump E EmptyOracle) := by
  sorry
