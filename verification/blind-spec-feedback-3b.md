# Feedback on the second part, round 3, `Challenge2.lean`

`Challenge2.lean` is accepted. All of its statements have been proved, and it contains no empty or false statement. It is now frozen: please do not change it.

It needed one technical repair. In `ArithFormula.subst` these two lines were deleted, because Lean accepts the definition by structural recursion without them:

```text
termination_by φ => sizeOf φ
decreasing_by all_goals simp_wf
```

## One more clarification of the text

In the paragraph after Theorem 17 (§B.17) the second item now names its answer set. It replaces the earlier wording:

> With yes–no answers: if H is non-empty, has no computable element, and a computable judge verifies it in the limit or refutes it with certainty, then this judge can receive continuum many different answer sequences from the elements of H (Theorem 9).

Please take this into account in `Challenge3.lean`.

## Next

The page "Feedback on the second part, round 2" still applies to the other files: its new wordings, the proved facts, the `nonempty_…` theorems and the compiler output. Please go on with `Challenge2b.lean`, complete, and then with the other files in the given order, one at a time, each time after "next".
