# Version 3 of the specification (rejected)

`Challenge.lean`, `ambiguities.md`, `V3Refuted.lean` and `differences.md` as they were at commit `4bae796`.
Version 3 compiles, but the four notions of testability in it are defined as `True`, and so are 18 of its 25
statements. `V3Refuted.lean` proves this in 13 theorems. The files are kept as a record; they are not part of the
library, of `verify.sh` or of the CI. To check them, check out `4bae796` and run `./verification/verify.sh`.
The specification in use is `../Challenge.lean`.
