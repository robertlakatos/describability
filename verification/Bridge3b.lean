import Bridge3

/-! The definitions of `Challenge3b.lean`, copied word for word; the statements are proved in
`Solution3b.lean`. That the copy agrees with the specification is checked by Comparator. -/

open MeasureTheory
open scoped ENNReal
open Classical

/-- “Refutable with certainty relative to x for natural-number respondents.”
(Proposition 18(e), §B.18) -/
def RelNatRefutableWithCertainty (x : NatBehaviour)
    (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, OracleComputableFrom x M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true
