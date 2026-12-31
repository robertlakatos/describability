import Lean

/-!
# Private names of another module

`deriving Encodable` puts its auxiliary functions under private names, and a private name contains the
name of the module. Comparator requires that the solution has the same constants as the specification,
under the same names. `as_module M cmd` runs the command `cmd` so that its private names are those of the
module `M`. It changes nothing else, and it proves nothing: whether the constants really agree is checked by
Comparator, and their correctness by the kernels.
-/

open Lean Elab Command

/-- Runs a command with the private names of the given module. -/
elab "as_module " m:ident c:command : command => do
  let old := (← getEnv).mainModule
  modifyEnv (·.setMainModule m.getId)
  try elabCommand c finally modifyEnv (·.setMainModule old)
