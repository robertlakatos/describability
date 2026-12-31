import Challenge3b
import SpecLintCore

/-! The vacuity check of `SpecLintCore.lean`, run on `Challenge3b.lean`. It does not find that
`PartialComputableIndexing` and `OracleProgramEnumeration` have no instance; that is proved in
`NonVacuity2c.lean` and `NonVacuity3b.lean`. -/

#vacuity_lint Challenge3b
