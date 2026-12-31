# Feedback on the second part, round 1

Your files `Challenge2.lean`, `Challenge3.lean`, `Challenge4.lean`, `Challenge4b.lean` and `ambiguities2.md` are kept unchanged in the project history. Please write the next version of each. The rules of the task still apply: work only from the text (`vak-specifikacio-2-resz.md`, with the changes below) and Mathlib; no web search, no repository; no placeholders.

This page gives you compiler output, points you to sentences of the text, and lists what is still missing. It does not tell you how to solve anything. If you think a remark is wrong, say so in `ambiguities2.md` and keep your version.

## 1. What changed in the text

Your list "Not done" was right in several places: the text cited some notions without defining them. The paper now defines them. These passages are part of the text from now on.

**Appendix A.6, new wording:** "A respondent *with memory* is a function σ: ℕ^{<ℕ} → A whose answer depends on all questions so far, including the current one."

**Appendix B.17, the paragraph after Theorem 17, new wording:**

> Three earlier results carry over to respondents with memory (C.1). Let H be a set of respondents with memory, and let the judge see only the transcript given by its own rule q.
>
> - If H is non-empty and a judge verifies it with certainty, then it has a computable element (Theorem 1(a)).
> - If H is non-empty, has no computable element, and a computable judge verifies it in the limit or refutes it with certainty, then this judge can receive continuum many different answer sequences from the elements of H (Theorem 9).
> - For respondents that answer with natural numbers, f is hyperarithmetical exactly if there are a computable judge and a non-empty H such that the judge refutes H with certainty and a single Turing functional computes f from the answers of every element of H. The same is true for hypotheses H verifiable in the limit (Theorem 14).

**Appendix A.8 is new:**

> **A.8 Standard notions**
>
> The statements also use the following known notions (Soare, 1987; Sacks, 1990).
>
> - **Machine using randomness.** A Turing functional Φ that reads an infinite sequence r of fair coin tosses. It produces x if Φ^r(n) = x(n) for every n; the probability refers to r.
> - **Computable law.** A program gives the probability of every finite initial segment as a quotient of two integers.
> - **Complexity.** A program is a finite binary string. The fixed universal machine imitates every other machine, with programs longer by at most a constant that depends on the machine. Of the system F we use only that its theorems of the form “KC(x) > m” can be enumerated by a machine and are true.
> - **Arithmetic.** The signs of the language are 0, successor, addition, multiplication, = and <. A Π₁ sentence has the form ∀x δ(x), where every quantifier of δ is bounded. Peano arithmetic consists of the usual axioms for successor, addition, multiplication and order, and of the induction axiom for every formula. A theory is consistent if no contradiction can be derived from it.
> - **Indices of programs.** φ₀, φ₁, … is the usual enumeration of the partial computable functions. If φ_e gives 0 or 1 on every input, the relation it computes is: a ≤ b if φ_e(⟨a, b⟩) = 1. The field of the ordering consists of the numbers a with a ≤ a.
> - **Kleene’s O.** The smallest system of notations with the following properties. 1 ∈ O. If a ∈ O, then 2^a ∈ O and a <_O 2^a. If φ_e(n) ∈ O and φ_e(n) <_O φ_e(n+1) for every n, then 3·5^e ∈ O and φ_e(n) <_O 3·5^e for every n. The relation <_O is transitive.
> - **Jump.** x′ is the halting problem relative to x: the set of programs that halt given x. ∅′ is the halting problem, and ∅″ is its jump.

## 2. Please reread these sentences of the text

1. **A.1, arithmetical questions:** "σ₀, σ₁, … is a computable enumeration without repetition of the sentences of arithmetic". Compare it with the fields of `ArithmeticEnumeration`, and with item 7 of your notes on `Challenge2.lean`.
2. **A.8, arithmetic:** the signs of the language, the form of a Π₁ sentence, Peano arithmetic, consistency. Compare them with your definitions.
3. **A.6, respondent with memory**, new wording. Compare it with `memoryTranscript` and `memoryAnswerSequence`.
4. **The paragraph after Theorem 17**, new wording. `spec_17_thm9` as you wrote it is false; this has been proved in Lean. Compare it also with Proposition 18(e).
5. **Theorem 17(a):** "there is no verdict based on the transcript that singles out exactly the non-computable respondents, and no single respondent can be singled out from the transcript". Compare it with the kind of verdict used in `spec_17a_verdict` and `spec_17a_single`.
6. **Theorem 21(b):** "a single coin toss, without looking at the answers, verifies every hypothesis with reliability p". Compare it with `spec_21b_trivial`.
7. **Theorem 21(e):** "For respondents without memory all this is also true of questioning judges". Compare it with `spec_21e`.
8. **Table B1:** does its caption restrict the judge to a machine? Compare it with the columns about certainty in `spec_B1`.

## 3. What is still missing

27 of the requested names are in "Not done". The aim is a specification of every statement, so please write these too, in new files. **The limit of 300 lines was only a preference and is no reason to leave a statement out.** Use as many files as you need, each at most 1000 lines.

| New file | Statements |
| --- | --- |
| `Challenge2b.lean` | `spec_3`, `spec_3_data`, `spec_4a`, `spec_4b`, `spec_4b_converse`, `spec_4c`, `spec_5`, `spec_6`, `spec_6_events`, `spec_7a`, `spec_7b`, `spec_8` |
| `Challenge2c.lean` | `spec_13_element`, `spec_13_excludes`, `spec_13_refutable`, `spec_13_format`, `spec_14a`, `spec_14b`, `spec_14_limit`, `spec_14_sigma`, `spec_15_W`, `spec_15_O` |
| `Challenge3b.lean` | `spec_17_thm14`, `spec_18d_O`, `spec_18e` |
| `Challenge4c.lean` | `spec_22d`, `spec_22d_halting` |

If something still cannot be formalized, say exactly which definition the text lacks.

## 4. Order of work

Hand over one file at a time, complete, and stop after each: first the corrected `Challenge2.lean`, then `Challenge2b.lean`, `Challenge2c.lean`, `Challenge3.lean`, `Challenge3b.lean`, `Challenge4.lean`, `Challenge4b.lean`, `Challenge4c.lean`, and at the end `ambiguities2.md` for all of them. Go on when you are told "next". If you are given compiler messages, correct that file first.

Do not shorten or remove a definition or a statement to make a file compile.

## 5. Compiler output (Lean 4.37.1, Mathlib v4.37.1), unchanged

The three later files import files with errors, so further messages may appear once these are gone. A warning "declaration uses `sorry`" is expected.

### `Challenge2.lean`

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

### `Challenge3.lean`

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

### `Challenge4.lean`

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

### `Challenge4b.lean`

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
