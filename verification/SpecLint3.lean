import Challenge3
import SpecLintCore

/-! The vacuity check of `SpecLintCore.lean`, run on `Challenge3.lean`. That the structures that
are parameters of a statement have instances is not checked here but proved in
`NonVacuity3.lean`. -/

#vacuity_lint Challenge3
