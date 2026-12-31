# `ambiguities2.md` — consolidated specification notes, feedback round 1

This file records the interpretation choices for the complete next-version file set:

- `Challenge.lean` (the unchanged first-part dependency extracted from the supplied appendix)
- `Challenge2.lean`, `Challenge2b.lean`, `Challenge2c.lean`
- `Challenge3.lean`, `Challenge3b.lean`
- `Challenge4.lean`, `Challenge4b.lean`, `Challenge4c.lean`

The specification and the feedback document were treated as the only task sources. No web search, repository, or external source was used. The theorem proofs remain `by sorry`, as requested; definitions contain no `sorry`, `axiom`, `opaque`, or `native_decide`.

## Build order and module dependencies

Compile the files in this order:

1. `Challenge.lean`
2. `Challenge2.lean`
3. `Challenge2b.lean`
4. `Challenge2c.lean`
5. `Challenge3.lean`
6. `Challenge3b.lean`
7. `Challenge4.lean`
8. `Challenge4b.lean`
9. `Challenge4c.lean`

Each next-part file imports the preceding module. `Challenge.lean` is included unchanged as the prerequisite containing the definitions from the finished first part. The feedback-requested statements are kept in the separate files listed above; they have not been merged into one Lean source file.

## General choices

### Source and theorem policy

The formal statements follow the supplied Appendix A/B text and its feedback corrections. Every definition and theorem added for this version has a docstring that quotes or closely identifies the rendered sentence and section. Every theorem proof is `by sorry`; no definition uses a proof placeholder.

### Arithmetic syntax and truth — `Challenge2.lean`

- Arithmetic terms have exactly the constructors for variables, zero, successor, addition and multiplication. Arithmetic formulas use equality, `<`, negation, conjunction and existential quantification. Universal quantification and implication are abbreviations in the stated logical language.
- Variables are named by natural numbers. Formula substitution is named-variable substitution. The implementation stops at a binder for the same variable; it is not a fully general capture-avoiding substitution for arbitrary open replacement terms. The Tarski witness instances substitute closed numerals, so this limitation does not affect the use made in `Challenge2c.lean`.
- `TrueInNat` is defined by recursive satisfaction in the standard structure on `ℕ`. The environment is initialized to zero; for sentences, truth is independent of the environment.
- A bounded existential is represented in the usual form `∃x (x < t ∧ φ)`, with `x` not free in `t`. Bounded universal quantification can be expressed using the available negation and bounded existential constructors. `IsPiOneFormula` allows unbounded universal quantifiers only in the leading Π₁ prefix.
- The sentence enumeration is required to be computable and without repetition. The Π₁ enumeration is required to be computable and exhaustive, but is **not** required to be injective: the wording in A.1 attaches “without repetition” to the `σ` enumeration, and the explicit reason given for H4 uses that enumeration. This corrects the former extra `piOne_injective` field.
- `PA` contains the displayed successor, addition, multiplication and order axioms, together with the induction schema for every formula. The source does not separately define “elementary arithmetic”; `ElementaryArithmeticAxioms` is therefore interpreted as the non-induction arithmetic axioms explicitly listed in A.8. The Chaitin formal-system interface requires containment of that base, not containment of all of PA.
- A.8 defines consistency as the absence of a derivation of a contradiction but does not state a proof calculus or its exact logical axiom schemas. `ArithDerivable` is supplied as an explicit relation with theory assumptions, PA axioms, logical-validity axioms, modus ponens and generalization. Logical validity is interpreted semantically over all nonempty arithmetic structures; this is a clear classical-logic convention, but it is not a concrete coded Hilbert proof system. The precise proof calculus is a definition the text itself leaves unspecified.
- H4 is represented as a set of sentences containing PA, deciding every arithmetic sentence, deductively closed under the chosen derivability relation, and not deriving `¬(0 = 0)`.

### Complexity and randomness — `Challenge2b.lean`

- A program is a finite binary list. `UniversalBinaryPrinter` is an abstract universal output machine with a computable translator and additive constant overhead. The source does not give a particular universal machine or Gödel numbering, so the theorem is parameterized by this interface.
- `ComplexityFormalSystem` ties its computably enumerated arithmetic theorems to `arithmeticTheory` by an exact range condition, and separately enumerates the relevant `KC(x) > m`/observed-data claims with the soundness conditions needed for those claims. The “elementary arithmetic” base is the non-induction axiom set described above. The source does not give a concrete arithmetic encoding of Kolmogorov-complexity claims, so these claims use the explicit tagged `ComplexityClaim` type.
- A randomized machine is a computable finite-prefix oracle functional; it produces a sequence when each output bit is obtained from some finite coin prefix. Measurability of the output and ability events is stated separately.
- A coin law is described by its finite-cylinder probabilities. A computable law returns a rational value for every finite string. This is the finite-prefix representation required by A.8; no separate construction of a full measure extension is added here.
- A language `L` is represented by natural-number formula codes, a well-formedness predicate, and a satisfaction relation that singles out a law.
- Lemma 7(a) is stated in the direction written in the text: effective limit verification implies a uniformly indexed union of Π⁰₁ classes. The converse is not added as an extra requirement.

### Tarski witnesses, hyperarithmeticity and well-orderings — `Challenge2c.lean`

- Each natural-number response is decoded as an `Encodable` pair `(tₙ,wₙ)`. A failed decode does not satisfy the H5 clause. The minimal existential witness is `Nat.find` applied to the standard-natural truth of the substituted matrix.
- `H5` requires all five clauses at every index. Subformula and numeral instances are located in the sentence enumeration using exact syntactic equality.
- Since the base `Sigma11Definable` declaration was for primcodable countable types and did not give a `Primcodable` instance for `ℕ → ℕ`, natural-number response sequences use a separate `Sigma11NatClass` tree-on-pairs definition. This avoids the compiler-reported `Primcodable NatBehaviour` error and matches the Baire-space formulation in B.13–B.14.
- Hyperarithmetical functions are interpreted via the Δ¹₁ characterization of their graph. The Π¹₁ definition is the complement of Σ¹₁; completeness is expressed by computable many-one reductions.
- A.8 specifies the ordinary partial-computable enumeration `φₑ` but not a particular Gödel coding or pairing function. `PartialComputableIndexing` is therefore a universal, computable interface carrying a computable injective pairing code and evaluation function.
- Kleene's `O` is represented as the intersection of the notations of all systems satisfying the closure and transitivity conditions in A.8. The exact underlying partial-computable enumeration remains the parameter `E`.

### Questioning judges and memory — `Challenge3.lean`, `Challenge3b.lean`

- A memory respondent is now exactly a function from finite lists of natural-number questions to answers. On each round it is called with the earlier question list followed by the current question; the current question is therefore included, as required by the revised A.6 wording.
- The transcript is generated by the judge's own adaptive questioning rule. For no-memory respondents, the response is obtained from the fixed answer sequence at the question index.
- Theorem 17(a) is expressed both using the usual “eventually settles on yes” test and using a verdict on the complete sequence of transcript prefixes. This makes explicit that the verdict sees only the transcript generated by its own `q`.
- The revised paragraph after Theorem 17 is formalized with continuum many **answer sequences received from H**, not continuum many respondents. `MemoryAnswerSequences` is the set whose cardinality occurs in `spec_17_thm9`.
- The revised memory witness-format paragraph uses one Turing functional for the answers of every respondent in H. Both certainty-refutation and limit-verification by a computable questioning judge are stated.
- Oracle computation is represented by a computable finite-prefix oracle functional. Relative Σ¹₁ is a projection of an oracle-computable tree, and `HyperarithmeticalIn` is the Δ¹₁(x) condition on the graph of a function. These are the chosen Suslin–Kleene readings for “hyperarithmetical in x”.
- `spec_18c` formalizes the “refutable with certainty, or verifiable in the limit” disjunction for a singleton. `spec_18b` keeps distinct the two claims: an x-computable method cannot verify ordinary non-computability in the limit, and no method at all verifies non-computability relative to x in the limit.
- A.8 defines the jump but does not provide a concrete universal oracle-program numbering. `OracleProgramEnumeration` supplies the needed abstract universal finite-prefix program interface; `OracleJump` is the set of programs that halt relative to an oracle.
- Proposition 18(e) uses unbounded natural-number answers and the H5 singleton. Its certainty-refutation method is required to be computable relative to each oracle x; an ordinary computable refuter is a special case.

### Separated devices and stochasticity — `Challenge4.lean`

- In the GHZ separated-device statement, each device receives the entire finite history of earlier question pairs, but only its own current question. This is the revised wording, not the earlier profile-only formulation.
- The generic game types distinguish a device's own question type, answer type and the full question type. Finite question, answer and full-question types are required where finite sums, tables or computability are used.
- A guessing rule returns a Boolean membership decision for each possible question after the history; expected and actual hits are defined by finite sums. “Falls short by at most o(n)” is rendered as: for every positive ε, the expected-minus-actual deficit is eventually at most εn.
- The classical value is a supremum over fixed answer tables. Winning-rate limsup/liminf are represented by eventual upper/lower bounds. Definitions involving real division or infimum/supremum are marked noncomputable.
- Product-distribution claims explicitly carry measurable-space instances for the question space and sequence space. This addresses the feedback compiler failures for `MeasurableSpace (ℕ → Question)`.
- The probabilistic version includes the common i.i.d. distribution, positive probability for every question, almost-sure unguessability, no computable all-winning local model even if selected after the input, and almost-sure loss for every fixed local model. The separate counterexample showing why the common-distribution assumption cannot be dropped is intentionally excluded, as the requested `spec_19_random` list excludes that sentence.
- Table B1's caption does **not** restrict the judge to a machine. Its negative topological claims therefore quantify over arbitrary methods; only entries explicitly marked effective use computable methods. The hypotheses are separated according to the caption's assumptions (win/loss possible; at least two questions; no probability-one question).

### Randomized judges and the machine direction — `Challenge4b.lean`, `Challenge4c.lean`

- The “single coin toss” in Theorem 21(b) is represented by `SingleCoinTossJudge`: its verdict is the first coin bit and ignores the transcript/answers. The same fixed judge is shown to verify every H with reliability p≤1/2.
- The randomized questioning judge uses a no-memory respondent `ω`; it obtains the answer to question q from `ω q`. `spec_21e` asserts that a passive randomized judge can reproduce the eventual-yes event for every fixed respondent and coin sequence.
- The probability-one characterization uses arbitrary randomized judges, while the stated constructions for ¬K and the singleton counterexample explicitly require computable randomized judges. The randomized Corollary 10 clause rules out both reliability-above-one-half verification of H and reliability-above-one-half verification of its complement (randomized refutation of H).
- Theorem 22(c) distinguishes an arbitrary passive method (which verifies x-computability in the limit) from methods computable relative to x (which cannot verify either that property or its complement).
- A high oracle is defined by `x′ ≥ₜ ∅″`, implemented as `OracleComputableFrom (x′) (∅″)`. The halting problem is represented by `∅′`; `spec_22d` concerns ordinary computable behaviours K, not the different property of being computable from x.
- The sequence of true sentences without witnesses is the singleton behaviour given by `TrueInNat` on the sentence enumeration.

## Not done

No theorem identifier requested in the feedback's tables is omitted: all are present in the eight next-version Lean modules (`Challenge2.lean` through `Challenge4c.lean`). The following *concrete choices* are still parameterized because the text does not specify their encodings:

1. A particular universal binary machine and program encoding for Kolmogorov complexity (`UniversalBinaryPrinter`).
2. A particular syntactic proof calculus for “derivable” and a formal definition of “elementary arithmetic”. The current code chooses a logical-validity axiom convention and a non-induction arithmetic base, respectively; the text does not fix either in enough detail to identify a unique calculus/base.
3. A particular Gödel numbering and pairing code for `φₑ` (`PartialComputableIndexing`).
4. A particular universal oracle-program enumeration for the jump (`OracleProgramEnumeration`).
5. A particular concrete formula syntax for a fixed language L (`LawDescriptionLanguage`).

These are not omitted theorem names or empty placeholder definitions. They are explicit interfaces with their required computability/universality properties. Replacing them by one concrete encoding would require the missing encoding choices to be fixed.

## Feedback corrections addressed

- The arithmetic sentence enumeration is injective; the Π₁ enumeration is not unnecessarily required to be injective.
- The revised memory respondent definition includes the current question.
- The post-Theorem-17 cardinality is the cardinality of answer sequences received, not respondents.
- Theorem 17(a)'s transcript verdicts are restricted to the transcript generated by q.
- Theorem 21(b)'s no-answer single-toss verifier is explicit.
- Theorem 21(e) is stated for randomized questioning judges and passive simulation.
- Table B1 uses arbitrary judges in its topological columns.
- The reported type, noncomputability, finiteness and syntax issues were addressed in the corresponding revised files, including use of `Sigma11NatClass`, explicit finite-type assumptions, measurable-space assumptions and `noncomputable` declarations.

## Model, sources and compilation

Model/version: GPT-6. Sources: the uploaded specification text (including the supplied `Challenge.lean` appendix), the uploaded feedback round 1, and Mathlib only. Web/repository searches: none. Compilation: not run; Lean 4.37.1 and Lake are not installed in the execution environment. Static checks were performed for required theorem names, import order, docstrings, `sorry` placement, and file-size limits.


## Challenge5 — final-round interpretation choices

- `Challenge5.lean` imports `Challenge4b` and places every new declaration in `Part5`; the earlier files are left unchanged.
- The complexity input is a finite `List Bool`, not an infinite behaviour. `KC` is measured on finite binary strings. `UniversalBinaryPrinter` expresses the fixed universal machine and additive simulation overhead; `ComplexityFormalSystem` enumerates only the relevant complexity claims and includes their soundness.
- Partial programs are represented by computable, stage-bounded simulations. A program's partial value is the relation “some finite stage returns this output”; this avoids postulating a total computable universal evaluator with `Option` output. The computed binary relation is restricted to the diagonal field as stated in A.8.
- Kleene notation systems are parameterized by the partial-program enumeration. The notation set used for `O` is the intersection of the notation sets of all systems satisfying the stated closure/transitivity clauses.
- The two singleton claims in B.18(c) are separate: certainty refutation and limit verification relative to the same oracle. The O-recognition claim in B.18(d) is stated separately.
- The B.21(d) statements are separated into the continuum lower bound, its small-cardinality consequence for verification of `H` (not `Hᶜ`), and the witness-format characterization. The probability-one singleton counterexample remains the already completed `spec_21d_fails`.
- B.21(e) is restricted to computable randomized questioning judges, as “all this” refers to the computable-judge results in B.21(a),(d).
- B.22(d) is stated as the relative limit-verifiability characterization and separately identifies the halting-problem instance.
- All newly stated theorems use `by sorry` as required. Existence obligations are included for the machine/system interfaces and the fair-coin and computable-questioning-judge properties.
- The supplied uploads did not include `Challenge.lean`, `Challenge2.lean`, `Challenge2c.lean`, `Challenge3.lean`, `Challenge3b.lean`, or `Challenge4.lean`; therefore this file was written against the names exposed by `Challenge4b` and the uploaded `Challenge2b` excerpt. Compilation could not be run in this environment.

## Challenge6 — final corrections from Challenge5 feedback

`Challenge6.lean` starts with `import Challenge4b` and defines the fixed machine and index interpretations in `Part6`; `Challenge6b.lean` imports `Challenge6` for the statements that bring the total beyond 300 lines. Neither file imports `Challenge5`. The previously completed `spec_21d_thm9`, `spec_21d_cor10`, and `spec_21d_thm14` are not repeated.

- **(1) Universal binary machine and KC.** The universal machine is a fixed finite-step interpreter for an explicitly coded register-machine language. A universal binary program encodes a machine description in unary followed by its finite input; the interpreter runs that code, and the encoding-length statement makes the overhead depend only on the simulated machine. Printing means halting with a finite output. `KC` is the minimum program length, defined using `Nat.find` after the finite-string printing existence statement, rather than `sInf` of a possibly empty set. `ComplexityFormalSystem` contains only the computable enumeration and truth of `KC(x)>m` claims. It is the only structure parameter in Theorem 3, and `nonempty_ComplexityFormalSystem` is supplied.
- **(2) The partial-computable enumeration.** `registerProgramAt` decodes natural-number Gödel codes into the fixed register-machine language, and `PhiComputes` means that a finite computation halts with the specified value. This is a fixed enumeration rather than a parameterized interface that may enumerate no halting programs. The supporting enumeration statement records that every program code in the chosen machine language occurs.
- **(3) Computable well-orderings.** `ComputedField` is exactly the diagonal field. `RelationIsFieldSupported` explicitly requires every related pair to lie in that field. `IsComputedWellOrdering` additionally requires total comparability, antisymmetry, transitivity, and a least element in every nonempty subset of the field; the former clause that was automatically satisfied by choosing `b=a` is gone.
- **(4) Kleene's O.** `KleeneNotationSystem.limit` includes both conclusions required by A.8: `3*5^e` is a notation and every value `φ_e(n)` is below it. The field is named `carrier`, not the reserved word `notation`. `KleeneO` and `KleeneOLess` are intersections over all systems satisfying the conditions; an ambient system is explicitly provided so the family is nonempty.
- **(5) Relative singleton testing.** The two B.18(c) statements use the checked existing notions `RelRefutesWithCertainty` and `RelVerifiesInLimit` directly. They are separate equivalences, not new `RelativeCertainRefuter` or `RelativeLimitDecides` predicates.
- **(6) Computable randomized questioning judges.** `ComputableRandomizedQuestioningJudge` requires computable finite-prefix procedures for both questions and verdicts, plus coherence: once a finite coin prefix determines an output, every extension determines the same output. `spec_21e_computable` uses this predicate and concludes a passive judge satisfying the existing `ComputableRandomizedMethod` condition.
- **(7) Oracle programs and the jump.** No oracle-enumeration structure is a parameter. The same fixed register-machine interpreter has an oracle-read instruction; `runOracleProgramFuel` runs a fixed program against a finite oracle prefix, and `OracleJump` is the characteristic sequence of programs that halt relative to that oracle. `HighOracle` is exactly the reduction `x′ ≥ₜ ∅″`; `spec_22d` has no enumeration parameter and `spec_22d_halting` identifies `∅′` as high.

The ten requested statements are present across `Challenge6.lean` and `Challenge6b.lean`. All newly stated theorems use `by sorry`; definitions do not use `sorry`. `spec_21d_thm9`, `spec_21d_cor10`, and `spec_21d_thm14` remain only in the earlier module. Lean 4.37.1 and Lake are not installed in the execution environment, so compilation was not possible; this is a source-level construction, not a verified successful build. The separate `Challenge2c.lean` source was not present among the mounted uploads, so the exact imported API for `Pi11Complete` and related declarations could not be independently checked against that file.
