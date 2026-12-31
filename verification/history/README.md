# Retired files

They are kept as a record; they are not part of the library, of `verify.sh` or of the CI.

## `Challenge5.lean`, `Refuted5.lean`, `Refuted4b.lean`

As they were at commit `1c2f102`. To check them, check out that commit and run `./verification/verify.sh`.

- `Challenge5.lean`: 13 statements for the gaps of part two. It does not compile. `Refuted5.lean` proves of each of them, on copies of
  the definitions, whether it is true, false or empty. Three were true and need nothing of the faulty parts; they are now in
  `../Challenge5a.lean`. The others have new versions in `../Challenge6.lean` and `../Challenge6b.lean`.
- `Refuted4b.lean`: proves that `spec_21d` of an earlier `Challenge4b.lean` is false. That statement was removed; the three of
  `../Challenge5a.lean` and `spec_21d_fails` replace it.

## `Challenge4c.lean`, `Empty4c.lean`

As they were at commit `b1c8abb`. `Challenge4c.lean` had two statements, `spec_22d` and `spec_22d_halting`, about every
`OracleProgramEnumeration`; `Empty4c.lean` proves that there is none, so the statements said nothing. At the same time
`spec_15_W` and `spec_15_O` were removed from `../Challenge2c.lean` and `spec_18d_O` from `../Challenge3b.lean`, with the definitions
that only these used, for the same reason (`../Refuted2.lean`). The five statements have new versions in `../Challenge6b.lean`.

## Version 3 of the specification (rejected)

`Challenge.lean`, `ambiguities.md`, `V3Refuted.lean` and `differences.md` as they were at commit `4bae796`.
Version 3 compiles, but the four notions of testability in it are defined as `True`, and so are 18 of its 25
statements. `V3Refuted.lean` proves this in 13 theorems. To check them, check out `4bae796` and run `./verification/verify.sh`.
The specification in use is `../Challenge.lean`.
