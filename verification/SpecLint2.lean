import Challenge2
import SpecLintCore

/-! The vacuity check of `SpecLintCore.lean`, run on `Challenge2.lean`. That the structures that
are parameters of a statement have instances is not checked here but proved in
`NonVacuity2.lean`. -/

#vacuity_lint Challenge2
