import Bridge3b
import NegativeLemmas

/-!
# The two statements of `Challenge4c.lean` are empty

`spec_22d` and `spec_22d_halting` speak about every `OracleProgramEnumeration`. There is none, by
diagonalization: the structure asks for a total computable function that is universal for the total
computable functions of finite prefixes. So both statements hold without saying anything about the jump or
high oracles, and they are not listed as solved. `Refuted2.lean` shows the emptiness for a copy of the
structure; here it is the structure of `Bridge3b.lean`, the same as in the specification.
Theorem 22(d) itself is proved in the repository: `K_effLimitVerifiableRel_iff` and
`K_verifiable_from_halting` in `Describability/HighOracle.lean`.
-/

namespace Empty4c

/-- There is no enumeration of the oracle programs in this sense.
Label: refutation (emptiness) of a specified definition. -/
theorem isEmpty_oracleProgramEnumeration : IsEmpty OracleProgramEnumeration := by
  refine ⟨fun E => ?_⟩
  let d : ℕ → Option Bool := fun n => bif (E.run (n, [n])).isSome then none else some true
  have hd : Computable d := Computable.cond (Primrec.option_isSome.to_comp.comp
      (E.run_computable.comp (Computable.id.pair (Computable.list_cons.comp Computable.id
        (Computable.const []))))) (Computable.const none) (Computable.const (some true))
  obtain ⟨e, he⟩ := E.universal
    { run := fun p => p.1.head?.bind d
      computable_run := Computable.option_bind (Primrec.list_head?.to_comp.comp Computable.fst)
        (hd.comp Computable.snd).to₂
      coherent := by
        rintro s t a b ⟨u, rfl⟩ h
        cases s with
        | nil => simp at h
        | cons x s => simpa using h }
  have h : E.run (e, [e]) = d e := by simpa using he [e]
  simp only [d] at h
  cases h' : E.run (e, [e]) <;> simp [h'] at h

#print axioms Empty4c.isEmpty_oracleProgramEnumeration

end Empty4c
