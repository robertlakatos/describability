import Bridge6KC

/-!
# Theorem 3 for the KC of `Challenge6.lean`

The proof is that of Berry and Chaitin: search for a string with a proof of KC(x) > 2^j; the search is described by
j + constant bits.
-/

open Part6

namespace Bridge6

/-- The length of a description on the universal machine. -/
theorem length_encode (P : RegisterProgram) (input : BinaryProgram) :
    (encodeUniversalBinaryProgram P input).length = input.length + Encodable.encode P + 1 := by
  simp [encodeUniversalBinaryProgram]
  omega

#print axioms Bridge6.length_encode

/-- For every formal system there is a c such that it proves KC(x) > c for no x. -/
theorem berry (F : ComplexityFormalSystem) : ∃ c : ℕ, ∀ x : List Bool, ¬ F.provesGreater x c := by
  classical
  by_contra hcon
  push Not at hcon
  -- the first theorem of the form KC(x) > 2^j
  let g : ℕ → ℕ → Option (List Bool) := fun j n =>
    (F.theoremEnumerator n).bind fun p => if p.2 = 2 ^ j then some p.1 else none
  have hg : Computable₂ g := by
    have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    refine Computable.option_bind (F.enumerator_computable.comp Computable.snd) ?_
    exact (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
      (hpow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to_comp
  obtain ⟨P, hP⟩ := Machine6.exists_printer (Partrec.rfindOpt hg)
  set j := Encodable.encode P + 2 with hj
  obtain ⟨x₀, h₀⟩ := hcon (2 ^ j)
  obtain ⟨n₀, hn₀⟩ := (F.enumerates _ _).1 h₀
  have hd : (Nat.rfindOpt (g j)).Dom := Nat.rfindOpt_dom.2 ⟨n₀, x₀, by simp [g, hn₀]⟩
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hd
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hx
  obtain ⟨⟨y, m⟩, hp, hq⟩ := Option.bind_eq_some_iff.1 hn
  -- it is true, but x has a short program
  split_ifs at hq with hm
  obtain rfl : y = x := Option.some.inj hq
  have h1 := F.sound y m ((F.enumerates _ _).2 ⟨n, hp⟩)
  have h2 : KC y ≤ j + Encodable.encode P + 1 := by
    refine Nat.find_min' (exists_universal_program_for_string y)
      ⟨encodeUniversalBinaryProgram P (List.replicate j true), ?_, Machine6.printed_of_run (hP j y hx)⟩
    rw [length_encode, List.length_replicate]
  have h3 : Encodable.encode P < 2 ^ Encodable.encode P := Nat.lt_two_pow_self
  have h4 : 2 ^ j = 4 * 2 ^ Encodable.encode P := by rw [hj, pow_add]; ring
  change m = 2 ^ j at hm
  omega

#print axioms Bridge6.berry

/-- So KC is never 0. -/
theorem kc_pos (x : List Bool) : 0 < KC x := by
  classical
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨p, hp, hx⟩ : ∃ p : BinaryProgram, p.length = KC x ∧ UniversalMachinePrints p x :=
    Nat.find_spec (exists_universal_program_for_string x)
  rw [h, List.length_eq_zero_iff] at hp
  exact Machine6.not_prints_nil x (hp ▸ hx)

#print axioms Bridge6.kc_pos

/-- A formal system that proves one statement: KC of the empty string is greater than 0. -/
def oneTheorem : ComplexityFormalSystem where
  provesGreater x m := x = [] ∧ m = 0
  theoremEnumerator _ := some ([], 0)
  enumerator_computable := Computable.const _
  enumerates x m := by simp [eq_comm]
  sound x m h := by rw [h.2]; exact kc_pos x

end Bridge6
