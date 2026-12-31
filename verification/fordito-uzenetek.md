# Compiler messages, part two, first round

Lean 4.37.1, Mathlib v4.37.1, options `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`. The messages are complete and unchanged. The files were compiled exactly as received. Numbers are `line:column`.

`Challenge3.lean`, `Challenge4.lean` and `Challenge4b.lean` import files that do not compile. Compiled in the ordinary way, each of them stops at its first line, because the imported file has not been built. To obtain their own messages, everything that Lean could elaborate in the imported files was made available to them, with the declarations that contain errors left as Lean left them.

| File | SHA-256 | Errors |
| --- | --- | --- |
| `Challenge2.lean` | `e79d143f37523e14ba5bf498b2be51c1b507007d4eeb912b17c554326b08e81d` | 9 |
| `Challenge3.lean` | `b13c8afdbe5dd8660a4efed23a806ff7e7d96d300168a84e06b1fee072795555` | 1 |
| `Challenge4.lean` | `060e2231ccaf007df50c4c611a7bee0f4461619c0f6dd6be4f7d26c4aaf8f50c` | 19 |
| `Challenge4b.lean` | `4ab4307257f79dcfce1efc5571bf70795304255bd62199992de3f8fb18420848` | 2 |

## `Challenge2.lean`

```text
verification/Challenge2.lean:11:8: warning: declaration uses `sorry`
verification/Challenge2.lean:18:8: warning: declaration uses `sorry`
verification/Challenge2.lean:34:30: error: No deriving handlers have been implemented for class `Primcodable`
verification/Challenge2.lean:43:30: error: No deriving handlers have been implemented for class `Primcodable`
verification/Challenge2.lean:98:39: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat standardArithmetic.Carrier 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  standardArithmetic.Carrier
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2.lean:104:4: error: fail to show termination for
  ArithTerm.subst
with errors
failed to infer structural recursion:
Not considering parameter x of ArithTerm.subst:
  it is unchanged in the recursive calls
Cannot use parameter r:
  failed to eliminate recursive application
    subst x t r
Cannot use parameter #3:
  failed to eliminate recursive application
    subst x t r


Could not find a decreasing measure.
The basic measures relate at each recursive call as follows:
(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
             r x2
1) 107:22-33 ?  ?
2) 108:22-33 _  _
3) 108:36-47 _  _
4) 109:22-33 _  _
5) 109:36-47 _  _
Please use `termination_by` to specify a decreasing measure.
verification/Challenge2.lean:132:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Finset.toList', which is 'noncomputable'
verification/Challenge2.lean:136:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'closeArithFormula', which is 'noncomputable'
verification/Challenge2.lean:194:24: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable ArithFormula

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2.lean:198:21: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable ArithFormula

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2.lean:216:16: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Decidable (n ∈ S)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge2.lean:220:8: warning: declaration uses `sorry`
verification/Challenge2.lean:255:8: warning: declaration uses `sorry`
verification/Challenge2.lean:264:8: warning: declaration uses `sorry`
verification/Challenge2.lean:273:8: warning: declaration uses `sorry`
verification/Challenge2.lean:282:8: warning: declaration uses `sorry`
verification/Challenge2.lean:290:8: warning: declaration uses `sorry`
```

## `Challenge3.lean`

```text
verification/Challenge3.lean:43:8: warning: declaration uses `sorry`
verification/Challenge3.lean:51:8: warning: declaration uses `sorry`
verification/Challenge3.lean:62:8: warning: declaration uses `sorry`
verification/Challenge3.lean:70:8: warning: declaration uses `sorry`
verification/Challenge3.lean:78:8: warning: declaration uses `sorry`
verification/Challenge3.lean:83:8: warning: declaration uses `sorry`
verification/Challenge3.lean:92:8: warning: declaration uses `sorry`
verification/Challenge3.lean:115:28: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable NatBehaviour

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge3.lean:117:8: warning: declaration uses `sorry`
verification/Challenge3.lean:139:8: warning: declaration uses `sorry`
verification/Challenge3.lean:144:8: warning: declaration uses `sorry`
verification/Challenge3.lean:150:8: warning: declaration uses `sorry`
verification/Challenge3.lean:155:8: warning: declaration uses `sorry`
verification/Challenge3.lean:175:8: warning: declaration uses `sorry`
verification/Challenge3.lean:194:8: warning: declaration uses `sorry`
verification/Challenge3.lean:199:8: warning: declaration uses `sorry`
verification/Challenge3.lean:235:8: warning: declaration uses `sorry`
verification/Challenge3.lean:244:8: warning: declaration uses `sorry`
verification/Challenge3.lean:252:8: warning: declaration uses `sorry`
verification/Challenge3.lean:256:8: warning: declaration uses `sorry`
verification/Challenge3.lean:260:8: warning: declaration uses `sorry`
verification/Challenge3.lean:289:8: warning: declaration uses `sorry`
verification/Challenge3.lean:294:8: warning: declaration uses `sorry`
```

## `Challenge4.lean`

```text
verification/Challenge4.lean:26:8: warning: declaration uses `sorry`
verification/Challenge4.lean:43:8: warning: declaration uses `sorry`
verification/Challenge4.lean:52:8: warning: declaration uses `sorry`
verification/Challenge4.lean:61:8: warning: declaration uses `sorry`
verification/Challenge4.lean:93:8: warning: declaration uses `sorry`
verification/Challenge4.lean:100:8: warning: declaration uses `sorry`
verification/Challenge4.lean:113:10: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Fintype Question

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge4.lean:118:72: error(lean.invalidField): Invalid field `card`: The environment does not contain `Function.card`, so it is not possible to project the field `card` from an expression
  fun k ↦ G (M (questionHistory z k)) (z k)
of type `ℕ → Bool`
verification/Challenge4.lean:115:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', which is 'noncomputable'
verification/Challenge4.lean:130:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Real.instDivInvMonoid', which is 'noncomputable'
verification/Challenge4.lean:142:5: error: unexpected token 'in'; expected ','
verification/Challenge4.lean:140:9: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:140:33: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:140:51: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:141:13: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:145:70: error(lean.invalidField): Invalid field `card`: The environment does not contain `Function.card`, so it is not possible to project the field `card` from an expression
  fun k ↦ z k ∈ g (questionSeqPrefix z k)
of type `ℕ → Prop`
verification/Challenge4.lean:149:27: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Primcodable (Finset Q)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge4.lean:153:8: warning: declaration uses `sorry`
verification/Challenge4.lean:163:8: warning: declaration uses `sorry`
verification/Challenge4.lean:177:8: warning: declaration uses `sorry`
verification/Challenge4.lean:192:9: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  MeasurableSpace (ℕ → Q)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge4.lean:200:9: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  MeasurableSpace (ℕ → Q)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge4.lean:210:9: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  MeasurableSpace (ℕ → Question)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge4.lean:220:9: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:221:42: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:224:29: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:225:43: error(lean.unknownIdentifier): Unknown identifier `Question`

Note: It is not possible to treat `Question` as an implicitly bound variable here because it has multiple characters while the `relaxedAutoImplicit` option is set to `false`.
verification/Challenge4.lean:228:8: warning: declaration uses `sorry`
verification/Challenge4.lean:251:9: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  MeasurableSpace (ℕ → Question)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
verification/Challenge4.lean:261:8: warning: declaration uses `sorry`
```

## `Challenge4b.lean`

```text
verification/Challenge4b.lean:27:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:32:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:37:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:42:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:56:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:89:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:110:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:129:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:137:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:144:185: error: unexpected token '/--'; expected 'lemma'
verification/Challenge4b.lean:146:83: error: unexpected token '/--'; expected 'lemma'
verification/Challenge4b.lean:150:8: warning: declaration uses `sorry`
verification/Challenge4b.lean:168:8: warning: declaration uses `sorry`
```
