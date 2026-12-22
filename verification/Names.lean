import Describability
open Lean

/-! Names of the non-internal declarations of the `Describability` namespace, one per line (for the nanoda export). -/

#eval show CoreM Unit from do
  for (n, _) in (← getEnv).constants.toList do
    if (`Describability).isPrefixOf n && !n.isInternalDetail then
      IO.println s!"NAME {n}"
