# Compiler messages, part two, second round

Lean 4.37.1, Mathlib v4.37.1, options `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`. The messages are complete and unchanged. The files were compiled exactly as received. Numbers are `line:column`.

Every file imports the one before it, and `Challenge2.lean` does not compile. Compiled in the ordinary way, each later file stops at its first line, because the imported file has not been built. To obtain their own messages, everything that Lean could elaborate in the imported files was made available to them, with the declarations that contain errors left as Lean left them.

| File | SHA-256 | Errors |
| --- | --- | --- |
| `Challenge2.lean` | `215b1e3d9dc47562b638c5097770eb2818a0132a29708a83aa3927e5c00aa145` | 2 |
| `Challenge2b.lean` | `9312b4162006cbe615603276213b5945d08bd33ae2271a73c44de60d330c7719` | 10 |
| `Challenge2c.lean` | `1741b3c6378d0525de39962c3420824d2d50f658f7319cd1692bce59247a5b08` | 4 |
| `Challenge3.lean` | `c510b4edcafff813181896b4a870d8fd772faa0f25ed4c64a00201377089eecc` | 3 |
| `Challenge3b.lean` | `73f8e02715e7c5aa450cd2b777e30c9ca005ae6def0bcf4d1742dcf5bb6e9818` | 1 |
| `Challenge4.lean` | `ef456a8f4ab2ec56f867a682fc37be394fd4576c48f904ca242e27602e9649f7` | 2 |
| `Challenge4b.lean` | `7900d0870e51ebbf30ee449188ff00ac678697809667737f012435d63a7a82ab` | 1 |
| `Challenge4c.lean` | `78a4c4fab7a4ef9cdd90ef947275d6b91a70e786e0d99113caa287697d741904` | 0 |

## `Challenge2.lean`

```text
verification/Challenge2.lean:11:8: warning: declaration uses `sorry`
verification/Challenge2.lean:18:8: warning: declaration uses `sorry`
verification/Challenge2.lean:131:0: error: one parameter bound in `termination_by`, but the body of ArithFormula.subst only binds 0 parameters.
verification/Challenge2.lean:319:8: warning: declaration uses `sorry`
verification/Challenge2.lean:343:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (TrueInNat (E.piOne n))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2.lean:358:8: warning: declaration uses `sorry`
verification/Challenge2.lean:367:8: warning: declaration uses `sorry`
verification/Challenge2.lean:376:8: warning: declaration uses `sorry`
verification/Challenge2.lean:386:8: warning: declaration uses `sorry`
verification/Challenge2.lean:394:8: warning: declaration uses `sorry`
```

## `Challenge2b.lean`

```text
verification/Challenge2b.lean:37:56: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  b ≥ 0
  a ≥ 0
  a - b ≥ 0
where
 a := ↑i
 b := ↑s.length
verification/Challenge2b.lean:51:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Encodable Behaviour

Hint: Adding the command `deriving instance Encodable for Behaviour` may allow Lean to derive the missing instance.
verification/Challenge2b.lean:51:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Encodable Behaviour

Hint: Adding the command `deriving instance Encodable for Behaviour` may allow Lean to derive the missing instance.
verification/Challenge2b.lean:51:11: error: unsolved goals
case sequence
a✝¹ : Behaviour
a✝ : ℕ
⊢ sorry
      (Mathlib.Deriving.Encodable.S.cons✝ (Mathlib.Deriving.Encodable.S.nat✝ 0)
        (Mathlib.Deriving.Encodable.S.cons✝ (Mathlib.Deriving.Encodable.S.nat✝ sorry)
          (Mathlib.Deriving.Encodable.S.cons✝ (Mathlib.Deriving.Encodable.S.nat✝ (Encodable.encode a✝))
            (Mathlib.Deriving.Encodable.S.nat✝ 0)))) =
    some (ComplexityClaim.sequence a✝¹ a✝)

case observed
a✝¹ : List Bool
a✝ : ℕ
⊢ sorry
      (Mathlib.Deriving.Encodable.S.cons✝ (Mathlib.Deriving.Encodable.S.nat✝ 1)
        (Mathlib.Deriving.Encodable.S.cons✝ (Mathlib.Deriving.Encodable.S.nat✝ (Encodable.encode a✝¹))
          (Mathlib.Deriving.Encodable.S.cons✝ (Mathlib.Deriving.Encodable.S.nat✝ (Encodable.encode a✝))
            (Mathlib.Deriving.Encodable.S.nat✝ 0)))) =
    some (ComplexityClaim.observed a✝¹ a✝)
verification/Challenge2b.lean:51:22: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (a✝¹ = b✝¹)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2b.lean:51:35: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Repr Behaviour

Hint: Adding the command `deriving instance Repr for Behaviour` may allow Lean to derive the missing instance.
verification/Challenge2b.lean:59:35: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable (Option ArithFormula)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2b.lean:64:25: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable (Option ComplexityClaim)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2b.lean:82:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:88:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:114:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:137:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:143:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:149:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:157:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:165:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:191:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:215:19: error: unexpected token 'in'; expected ','
verification/Challenge2b.lean:225:5: error: unexpected token 'in'; expected ','
verification/Challenge2b.lean:229:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:236:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:265:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:271:8: warning: declaration uses `sorry`
verification/Challenge2b.lean:280:8: warning: declaration uses `sorry`
```

## `Challenge2c.lean`

```text
verification/Challenge2c.lean:15:2: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (TrueInNat (E.sentence n))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2c.lean:22:62: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  DecidablePred fun n ↦ TrueInNat (φ.subst x (arithNumeral n))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2c.lean:22:6: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (∃ m, TrueInNat (φ.subst x (arithNumeral m)))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2c.lean:59:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:64:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:69:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:76:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (TrueInNat (E.sentence n))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2c.lean:79:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:100:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:114:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:123:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:135:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:200:8: warning: declaration uses `sorry`
verification/Challenge2c.lean:245:8: warning: declaration uses `sorry`
```

## `Challenge3.lean`

```text
verification/Challenge3.lean:89:8: warning: declaration uses `sorry`
verification/Challenge3.lean:99:8: warning: declaration uses `sorry`
verification/Challenge3.lean:109:8: warning: declaration uses `sorry`
verification/Challenge3.lean:119:8: warning: declaration uses `sorry`
verification/Challenge3.lean:128:8: warning: declaration uses `sorry`
verification/Challenge3.lean:134:8: warning: declaration uses `sorry`
verification/Challenge3.lean:144:8: warning: declaration uses `sorry`
verification/Challenge3.lean:176:8: warning: declaration uses `sorry`
verification/Challenge3.lean:190:8: warning: declaration uses `sorry`
verification/Challenge3.lean:203:8: warning: declaration uses `sorry`
verification/Challenge3.lean:214:8: warning: declaration uses `sorry`
verification/Challenge3.lean:226:8: warning: declaration uses `sorry`
verification/Challenge3.lean:258:8: warning: declaration uses `sorry`
verification/Challenge3.lean:286:8: warning: declaration uses `sorry`
verification/Challenge3.lean:301:8: warning: declaration uses `sorry`
verification/Challenge3.lean:325:47: error: Application type mismatch: The argument
  J
has type
  QuestioningJudge ℕ
but is expected to have type
  QuestioningJudge Bool
in the application
  MemoryQuestioningVerifiesWithCertainty J
verification/Challenge3.lean:325:49: error: Application type mismatch: The argument
  H
has type
  Set (MemoryRespondent ℕ)
but is expected to have type
  Set (MemoryRespondent Bool)
in the application
  Hᶜ
verification/Challenge3.lean:335:41: error: Application type mismatch: The argument
  J
has type
  QuestioningJudge ℕ
but is expected to have type
  QuestioningJudge Bool
in the application
  MemoryQuestioningVerifiesInLimit J
verification/Challenge3.lean:370:8: warning: declaration uses `sorry`
verification/Challenge3.lean:381:8: warning: declaration uses `sorry`
verification/Challenge3.lean:390:8: warning: declaration uses `sorry`
verification/Challenge3.lean:397:8: warning: declaration uses `sorry`
verification/Challenge3.lean:436:8: warning: declaration uses `sorry`
verification/Challenge3.lean:443:8: warning: declaration uses `sorry`
```

## `Challenge3b.lean`

```text
verification/Challenge3b.lean:11:8: warning: declaration uses `sorry`
verification/Challenge3b.lean:36:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (OracleProgramHalts E x e)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge3b.lean:48:8: warning: declaration uses `sorry`
verification/Challenge3b.lean:63:8: warning: declaration uses `sorry`
```

## `Challenge4.lean`

```text
verification/Challenge4.lean:34:8: warning: declaration uses `sorry`
verification/Challenge4.lean:57:8: warning: declaration uses `sorry`
verification/Challenge4.lean:69:8: warning: declaration uses `sorry`
verification/Challenge4.lean:81:8: warning: declaration uses `sorry`
verification/Challenge4.lean:127:8: warning: declaration uses `sorry`
verification/Challenge4.lean:137:8: warning: declaration uses `sorry`
verification/Challenge4.lean:196:5: error: unexpected token 'in'; expected ','
verification/Challenge4.lean:202:5: error: unexpected token 'in'; expected ','
verification/Challenge4.lean:215:8: warning: declaration uses `sorry`
verification/Challenge4.lean:229:8: warning: declaration uses `sorry`
verification/Challenge4.lean:245:8: warning: declaration uses `sorry`
verification/Challenge4.lean:273:8: warning: declaration uses `sorry`
verification/Challenge4.lean:283:8: warning: declaration uses `sorry`
verification/Challenge4.lean:299:8: warning: declaration uses `sorry`
verification/Challenge4.lean:322:8: warning: declaration uses `sorry`
verification/Challenge4.lean:344:8: warning: declaration uses `sorry`
verification/Challenge4.lean:362:8: warning: declaration uses `sorry`
```

## `Challenge4b.lean`

```text
verification/Challenge4b.lean:39:34: error: Application type mismatch: The argument
  measurableSet_singleton b
has type
  MeasurableSet {b}
but is expected to have type
  MeasurableSet ?m.33
in the application
  measurable_pi_apply 0 (measurableSet_singleton b)
verification/Challenge4b.lean:42:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:49:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:56:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:63:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:82:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:130:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:155:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:182:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:192:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:202:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:227:8: warning: declaration uses `sorry`
```

## `Challenge4c.lean`

```text
verification/Challenge4c.lean:8:8: warning: declaration uses `sorry`
verification/Challenge4c.lean:13:8: warning: declaration uses `sorry`
```
