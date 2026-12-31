import Bridge3

/-! The definitions of `Challenge3b.lean`, copied word for word; the statements are proved in
`Solution3b.lean`. That the copy agrees with the specification is checked by Comparator. -/

open MeasureTheory
open scoped ENNReal
open Classical

/-- “An oracle program is an index for a procedure that reads finite prefixes of
an oracle and may halt with output true.” (Appendix A.8; Proposition 18) -/
structure OracleProgramEnumeration where
  run : ℕ × List ℕ → Option Bool
  run_computable : Computable run
  coherent : ∀ e s t b, (∃ u, t = s ++ u) →
    run (e, s) = some b → run (e, t) = some b
  universal : ∀ Φ : OracleTuringFunctional Unit Bool,
    ∃ e, ∀ s, run (e, s) = Φ.run (s, ())

/-- “The program e halts relative to oracle x if some finite oracle prefix lets it
return an output.” (Appendix A.8, jump) -/
def OracleProgramHalts (E : OracleProgramEnumeration)
    (x : NatBehaviour) (e : ℕ) : Prop :=
  ∃ n b, E.run (e, natPrefix x n) = some b

/-- “The jump x′ is the set of programs that halt given oracle x.”
(Appendix A.8) -/
noncomputable def OracleJump (E : OracleProgramEnumeration)
    (x : NatBehaviour) : NatBehaviour :=
  fun e => if OracleProgramHalts E x e then 1 else 0

/-- “The empty oracle ∅.” (Appendix A.8; Theorem 22(d)) -/
def EmptyOracle : NatBehaviour := fun _ => 0

/-- “An oracle x is high when x′ computes ∅″.” (Theorem 22(d), §B.22) -/
def IsHighOracle (E : OracleProgramEnumeration) (x : NatBehaviour) : Prop :=
  OracleComputableFrom (OracleJump E x)
    (OracleJump E (OracleJump E EmptyOracle))

/-- “Refutable with certainty relative to x for natural-number respondents.”
(Proposition 18(e), §B.18) -/
def RelNatRefutableWithCertainty (x : NatBehaviour)
    (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, OracleComputableFrom x M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true
