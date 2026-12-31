import NonVacuity6

/-! Deliberately wrong variant of `universalBinaryProgram_length`: the bit that ends the header is not counted. The variant is
false (`Negative6.n03_universalBinaryProgram_length`), and Comparator must reject it. -/

open Part6

/-- Wrong on purpose. -/
theorem Part6.universalBinaryProgram_length (P : RegisterProgram) (input : BinaryProgram) :
    (encodeUniversalBinaryProgram P input).length =
      input.length + Encodable.encode P := by
  sorry

/-- The variant is false: the length is one more. -/
theorem Negative6.n03_universalBinaryProgram_length : ¬ type_of% @Part6.universalBinaryProgram_length := by
  intro h
  have h1 := h [] []
  rw [Bridge6.length_encode] at h1
  omega

#print axioms Negative6.n03_universalBinaryProgram_length
