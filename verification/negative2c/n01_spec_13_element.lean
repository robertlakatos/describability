import NonVacuity2c

/-! Deliberately wrong variant of `spec_13_element`: the witnesses are all 0 instead of the least ones.
The variant is false (`Negative2c.n01_spec_13_element`), and Comparator must reject it. -/

/-- Wrong on purpose. -/
theorem spec_13_element (E : ArithmeticEnumeration) :
    H5 E = {fun n => Encodable.encode (TarskiTruthBit E n, 0)} := by
  sorry

/-- The variant is false. -/
theorem Negative2c.n01_spec_13_element : ¬ type_of% @spec_13_element := by
  intro h
  obtain ⟨E⟩ := Bridge2.nonempty_enumeration
  obtain ⟨⟨n, -, hn⟩, -⟩ := NonVacuity2c.leastWitness_examples E
  have h1 : CanonicalTarskiBehaviour E ∈ H5 E := Bridge2c.canonical_mem E
  rw [h E, Set.mem_singleton_iff] at h1
  have h2 := Encodable.encode_injective (congrFun h1 n)
  rw [hn] at h2
  exact one_ne_zero (congrArg Prod.snd h2)

#print axioms Negative2c.n01_spec_13_element
