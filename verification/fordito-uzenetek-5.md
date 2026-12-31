# Compiler messages, part two, fifth round

Lean 4.37.1, Mathlib v4.37.1, options `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`. Both files were compiled exactly as received. The messages are unchanged; from the second one only the list of the search folders was left out. Numbers are `line:column`.

| File | SHA-256 | Errors |
| --- | --- | --- |
| `Challenge6.lean` | `7abc7f7837eb7532e0f76d705e9a4d9251fae02c47a6d291312f895e232e0a63` | 1 |
| `Challenge6b.lean` | `ca19d1595ebe09e43405ed788244c7c7d4f446abb41bde622b8a150392ac78d6` | 1 |

## `Challenge6.lean`

```text
verification/Challenge6.lean:57:37: error: unexpected identifier; expected '}'
verification/Challenge6.lean:100:8: warning: declaration uses `sorry`
verification/Challenge6.lean:123:8: warning: declaration uses `sorry`
verification/Challenge6.lean:130:8: warning: declaration uses `sorry`
verification/Challenge6.lean:140:8: warning: declaration uses `sorry`
verification/Challenge6.lean:157:8: warning: declaration uses `sorry`
verification/Challenge6.lean:161:8: warning: declaration uses `sorry`
verification/Challenge6.lean:166:8: warning: declaration uses `sorry`
```

## `Challenge6b.lean`

```text
verification/Challenge6b.lean:1:0: error: unknown module prefix 'Challenge6'

No directory 'Challenge6' or file 'Challenge6.olean' in the search path entries:
```
