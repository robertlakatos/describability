import Challenge4b
import SpecLintCore

/-! The vacuity check of `SpecLintCore.lean`, run on `Challenge4b.lean`. That the structures that
are parameters of a statement have instances is not checked here but proved in
`NonVacuity4b.lean`. -/

#vacuity_lint Challenge4b
