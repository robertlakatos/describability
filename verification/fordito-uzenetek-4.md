# Compiler messages, part two, fourth round

Lean 4.37.1, Mathlib v4.37.1, options `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`. The messages are complete and unchanged. The file was compiled exactly as received. Numbers are `line:column`.

| File | SHA-256 | Errors |
| --- | --- | --- |
| `Challenge5.lean` | `d8940f33fac7747af0e85ee2cdccf2dc5a339e9a3cc8f39719aff31136e5d8b7` | 11 |

## `Challenge5.lean`

```text
verification/Challenge5.lean:12:8: warning: declaration uses `sorry`
verification/Challenge5.lean:23:4: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable (BinaryPrinter × BinaryProgram)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge5.lean:30:8: warning: declaration uses `sorry`
verification/Challenge5.lean:51:8: warning: declaration uses `sorry`
verification/Challenge5.lean:57:8: warning: declaration uses `sorry`
verification/Challenge5.lean:63:8: warning: declaration uses `sorry`
verification/Challenge5.lean:78:8: warning: declaration uses `sorry`
verification/Challenge5.lean:114:8: warning: declaration uses `sorry`
verification/Challenge5.lean:121:10: error: unexpected token ':'; expected '=>'
verification/Challenge5.lean:124:11: error: unexpected token ':'; expected '=>'
verification/Challenge5.lean:124:31: error: unexpected token '→'; expected '=>'
verification/Challenge5.lean:125:20: error: unexpected token '∧'; expected '=>'
verification/Challenge5.lean:126:58: error: unexpected token ')'; expected '=>'
verification/Challenge5.lean:130:12: error: unexpected token ':'; expected '=>'
verification/Challenge5.lean:134:8: warning: declaration uses `sorry`
verification/Challenge5.lean:140:62: error(lean.invalidField): Invalid field `notation`: The environment does not contain `Part5.KleeneNotationSystem.notation`, so it is not possible to project the field `notation` from an expression
  S
of type `KleeneNotationSystem E`
verification/Challenge5.lean:170:8: warning: declaration uses `sorry`
verification/Challenge5.lean:177:8: warning: declaration uses `sorry`
verification/Challenge5.lean:186:61: error(lean.invalidField): Invalid field `notation`: The environment does not contain `Part5.KleeneNotationSystem.notation`, so it is not possible to project the field `notation` from an expression
  S
of type `KleeneNotationSystem E`
verification/Challenge5.lean:184:87: error: unsolved goals
E : PartialComputableIndexing
⊢ Behaviour
verification/Challenge5.lean:190:8: warning: declaration uses `sorry`
verification/Challenge5.lean:196:8: warning: declaration uses `sorry`
verification/Challenge5.lean:203:8: warning: declaration uses `sorry`
verification/Challenge5.lean:213:8: warning: declaration uses `sorry`
verification/Challenge5.lean:222:8: warning: declaration uses `sorry`
verification/Challenge5.lean:237:8: warning: declaration uses `sorry`
verification/Challenge5.lean:242:8: warning: declaration uses `sorry`
verification/Challenge5.lean:249:8: warning: declaration uses `sorry`
verification/Challenge5.lean:266:8: warning: declaration uses `sorry`
verification/Challenge5.lean:273:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (∃ k, E.run (e, boolPrefix (fun n => decide (x n ≠ 0)) k, k) = some true)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge5.lean:288:8: warning: declaration uses `sorry`
verification/Challenge5.lean:293:8: warning: declaration uses `sorry`
```
