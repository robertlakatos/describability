import Challenge2c
import SpecLintCore

/-! The vacuity check of `SpecLintCore.lean`, run on `Challenge2c.lean`. It does not find that
`PartialComputableIndexing` has no instance, so that `spec_15_W` and `spec_15_O` are empty; that is
proved in `NonVacuity2c.lean`, together with the instances of the other parameters. -/

#vacuity_lint Challenge2c
