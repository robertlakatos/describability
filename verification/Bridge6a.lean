import Bridge4b

/-! The definition of `Challenge6b.lean` that does not need the register machine, copied word for word. -/

namespace Part6

/-- “A computable randomized questioning judge computes its questions and verdicts from coherent finite prefixes of the coin sequence.” (B.21(e)) -/
def ComputableRandomizedQuestioningJudge (J : RandomizedQuestioningJudge) : Prop :=
  ∃ qrun : List (ℕ × Bool) × List Bool → Option ℕ,
  ∃ vrun : List (ℕ × Bool) × List Bool → Option Bool,
    Computable qrun ∧ Computable vrun ∧
    (∀ s u v q, (∃ w, v = u ++ w) → qrun (s, u) = some q →
      qrun (s, v) = some q) ∧
    (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b →
      vrun (s, v) = some b) ∧
    (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

end Part6
