# Unified `ambiguities2.md`

## Scope

This file consolidates the ambiguity notes and explicit “Not done” lists for `Challenge2.lean`, `Challenge3.lean`, `Challenge4.lean` and `Challenge4b.lean`. The numbered decisions below preserve the readings used when writing each file.


---

## Part 2 — `Challenge2.lean`

## Ambiguities and formalization choices for `Challenge2.lean`

1. **Arithmetic variables and binding.** The text uses expressions such as `∃x τ(x)` but does not prescribe a syntax-tree representation. I used named variables indexed by `ℕ`, with `exists x` binding occurrences of that same index. This makes the witness substitution `τ(m)` explicit and avoids introducing a separate de Bruijn-index convention.

2. **Arithmetic language and truth.** I represented the language using terms built from variables, zero, successor, addition and multiplication, and formulas built from equality, negation, conjunction and existential quantification. The natural-number interpretation uses the standard operations on `ℕ`. `TrueInNat` evaluates a formula in the all-zero assignment; the set `ArithmeticTruth` restricts this to closed sentences. The enumeration structure ensures that the sentences used in Theorems 11 and 12 are closed.

3. **Peano arithmetic.** The paper names PA but does not list its axioms. I used the usual zero/successor axioms, the recursive equations for addition and multiplication, and the full induction schema, universally closing the displayed formulas. Equality is interpreted as actual equality in each structure.

4. **Consistency of the asserted theory.** “Consistent” can be formalized proof-theoretically or semantically. I chose semantic consistency: there is an arithmetic structure satisfying both the PA axiom set and every sentence in the asserted theory. This avoids silently introducing an unspecified proof calculus. It is the model-existence reading of consistency; equivalence with a proof-theoretic definition would use the completeness theorem for first-order logic and is not proved in this specification.

5. **Meaning of “extension of PA”.** `CompleteConsistentExtensionPA` requires the asserted set to contain every axiom in the defined PA set, decide each arithmetic sentence or its negation, and have a model of PA. This is the semantic extension reading, rather than a separately formalized syntactic theorem-closure relation.

6. **The enumerations `σₙ` and `ψₙ`.** The text fixes computable enumerations without repetition but does not give a particular coding. `ArithmeticEnumeration` is an explicit representation of any such pair: both enumerations are computable and injective, and their completeness fields say that they cover all arithmetic sentences and all Π₁ sentences, respectively. The statements in this file are parameterized by such an enumeration.

7. **Truth outside closed sentences.** `TrueInNat` is defined for every formula by using the all-zero assignment, because that gives a total Lean definition. Its intended use in the paper is on closed sentences. `ArithmeticTruth` explicitly imposes sentencehood, and `ArithmeticEnumeration.piOne_is_sentence` does so for the Π₁ sequence.

8. **Table 4 testability columns.** “Refutable in the limit” is represented as effective limit-verification of the complement. This follows the paper's definition of refutability as testability of the complement and the table's assumption of a machine judge.

## Not done

The following requested items are not formalized in this file. They are listed explicitly rather than being replaced by weakened statements or placeholders.

- `spec_3`, `spec_3_data`: a complete coding of binary programs, a universal printing machine, program length and Kolmogorov complexity, together with the formal-system provability predicate, has not been supplied.
- `spec_4a`, `spec_4b`, `spec_4b_converse`, `spec_4c`: the randomized producer functional and its measurable output events have not been formalized in this file.
- `spec_5`: a general formal-language representation and the corresponding law-description relation have not been formalized in this file.
- `spec_6`, `spec_6_events`: computable probability laws, finite-dimensional total variation distance and the event bound have not been formalized in this file.
- `spec_7a`, `spec_7b`, `spec_8`: computable-tree classes and isolated branches have not been formalized in this file.
- `spec_13_element`, `spec_13_excludes`, `spec_13_refutable`, `spec_13_format`: Tarski's witness behaviour and its five clauses have not been included in this file.
- `spec_14a`, `spec_14b`, `spec_14_limit`, `spec_14_sigma`: the additional witness-format characterizations have not been included in this file.
- `spec_15_W`, `spec_15_O`: the computable-relation index set and a full coding of Kleene's notation system `O` have not been included in this file.

---

## Part 3 — `Challenge3.lean`

## Ambiguities and formalization choices for `Challenge3.lean`

1. **Transcript representation.** Appendix A.6 says that the questioning rule sees the transcript so far, but does not prescribe a data structure. I represent each round by a pair `(question, answer)` and the finite transcript by a list of such pairs. The next question is computed from that list. For a respondent without memory, the answer to question `q` is `σ q`, following the stated type `σ : ℕ → A`.

2. **Passive methods over arbitrary answer alphabets.** The original `Method` in `Challenge.lean` is for binary behaviours. Theorem 16 is stated for a respondent with answer type `A`, and Theorem 14's witness formats use natural-number answers. I therefore introduced alphabet-polymorphic passive verification predicates on `List A → Bool`; their binary and natural-number instances express the corresponding notions from the text.

3. **Computable questioning judges.** I read “q and M are computable” as requiring both the questioning rule and verdict function to be computable on finite transcripts. No computability restriction is imposed in the arbitrary-judge halves of Theorem 16.

4. **Meaning of “settles on yes.”** For both ordinary and restarting judges, this means that the verdict is `true` at every sufficiently late finite transcript. “Settles on yes after finitely many steps” is represented by existence of one finite stage at which the verdict is `true`.

5. **Respondents with memory.** The paper gives a memory respondent as a function of the questions asked so far, not of the answer history. I therefore give it type `List ℕ → Bool`, and pass it the question components of the transcript. The transcript itself still contains both questions and answers because the questioning rule sees the full transcript.

6. **Theorem 17(b), computable respondent.** I interpret “computable respondent” as a computable strategy/function `σ : List ℕ → Bool`. I separately formalize the sequence of answers produced along the particular interaction with `q`, since the theorem also refers to a non-computable sequence of answers. A different reading could classify respondents by this realized sequence instead of by their full strategy.

7. **Restarting judge.** The text says that restarting allows the judge to reach every branch of the conversation tree, but does not give a query syntax. I model a restart query as an arbitrary finite question history `List ℕ`; the respondent returns the answer prescribed for that history. This captures access to off-path branches rather than just the single transcript generated by a fixed run.

8. **Transcript hypotheses in the paragraph after Theorem 17.** I represent a complete conversation by an infinite sequence of question-answer pairs, `ℕ → (ℕ × Bool)`, and its finite observations by list prefixes. Theorem 1(a), Theorem 9 and Corollary 10 are stated over these transcript sequences. The requested `spec_17_thm9` includes both the cardinality conclusion and the small-cardinality consequence.

9. **Oracle computability.** Mathlib's ordinary `Computable` predicate does not itself express computation relative to an arbitrary infinite oracle. I introduced an oracle Turing functional that reads finite prefixes of `x`, has a computable finite-stage simulation, and is coherent under extension of the oracle prefix. `OracleComputableFrom x f` means that this functional eventually returns `f(a)` for every input `a`. This is the intended Turing-reducibility reading of `χ ≤ₜ x`.

10. **Hyperarithmetical in an oracle.** I formalized relative Σ¹₁ definability by projection of branches of a computable tree whose tests can inspect finite prefixes of the fixed oracle and the witness. `HyperarithmeticalIn` is the conjunction of this property for the graph of `f` and its complement, following the Δ¹₁ characterization used in Appendix A.5.

11. **Theorem 18(a).** “A suitable x” is represented by existential quantification over `NatBehaviour`. This is a coding of an arbitrary oracle as a sequence of natural numbers. The three equivalences are stated separately for certainty verification, limit verification and certainty refutation.

12. **Theorem 18(c).** The singleton property is represented by the set `{χ}`. Both the certainty-refutation and limit-verification characterizations are stated, since the text says either property holds exactly when `χ ≤ₜ x`.

## Not done

- `spec_17_thm14`: the paragraph after Theorem 17 says Theorem 14 also holds in its limit form for memory respondents. The supplied material defines witness formats using a single sequence `y : ℕ → ℕ`, but does not specify how a memory strategy `ℕ^{<ℕ} → ℕ`, its question tree and the corresponding witness functional are to be combined. I have not silently identified these distinct objects.
- `spec_18d_O`: the conclusion about recognition of Kleene's notation system `O` requires a concrete coding and definition of `O`. The supplied appendix cites its Π¹₁-completeness but does not define the notation system or its index coding. I have not introduced an arbitrary set and called it `O`.
- `spec_18e`: Proposition 13's specific behaviour `y*` is not present in the imported `Challenge2.lean`, and that file does not define the five Tarski-witness clauses. A faithful statement needs the explicit encoding of answer/witness pairs and the least-witness construction. I have therefore left this statement out rather than asserting it for an unspecified behaviour.

---

## Part 4 — `Challenge4.lean` and `Challenge4b.lean`

## Ambiguities and formalization choices for `Challenge4.lean` and `Challenge4b.lean`

1. **Corrected GHZ device information (§B.19, Theorem 19(a)).** The first-part version `spec_19a_GHZ` in `Challenge.lean` lets a device depend only on its own earlier questions. The second-part wording explicitly says that each device may know *all* earlier questions, while it sees only its own current question. I therefore introduced `GHZSeparatedDevice := List (Bool × Bool) → Bool → Bool`: the history contains the earlier global `(x,y)` pairs, and the final argument is that device's own current question (`x`, `y`, or `x XOR y`).

2. **Local and non-local models (§B.19, Theorem 19(c)).** A local model is still the history-dependent answer-table function from `Challenge.lean`; its current table cannot depend on the current question. The non-local model is a separate function from the full current question to an answer table. The existence of a possibly non-computable local model is stated separately from the existence of a computable full-question model.

3. **Question-sequence testing (§§B.19–B.20).** The binary `Method` in `Challenge.lean` only handles Boolean behaviours. For question sequences over an arbitrary finite alphabet, I added the corresponding `QuestionMethod`, prefix, certainty-verification and limit-verification predicates rather than encoding questions as bits.

4. **Theorem 19(e).** “They win every round” is represented by the observed Boolean outcome sequence. The hypothesis is that every entry is `true`; its complement is witnessed by a finite prefix containing `false`. This captures the testable observation (a loss) rather than requiring the judge to know the internal local-model function.

5. **The i.i.d. law.** The text does not fix a measure construction for an infinite sequence of finite-valued questions. `IsIIDQuestionLaw` specifies the probability of every finite cylinder as the product of the corresponding one-round probabilities, and also requires a probability measure and a normalized finite distribution. This is the finite-cylinder characterization of independent, identically distributed coordinates. It is reused in `spec_19_random`, `spec_20c` and `spec_20c_fixed`.

6. **The probabilistic statement after Theorem 19.** `spec_19_random` assumes the common distribution and positive probability of every question, and states all three requested conclusions: almost-sure unguessability, almost-sure absence of any computable perfect local model (including one selected after seeing the input), and almost-sure failure of each fixed local model. It deliberately does not formalize the separate sentence explaining why the common-distribution assumption cannot be dropped, as the task list expressly excludes that sentence.

7. **The definition of ν-stochasticity.** The phrase “falls short of the expected number by at most o(n)” is rendered by the epsilon formulation: for every positive ε, eventually `expected hits − actual hits ≤ ε*n`, for every computable rule that names a finite set of questions from the past. This is the usual sublinear-deficit reading.

8. **Classical value and winning rates.** The classical value is the supremum of the winning probabilities over the finite set of answer tables. For a fixed local model on a fixed input, the empirical winning rate uses the first `n` rounds; its upper and lower limits are represented by the infimum of eventual upper bounds and the supremum of eventual lower bounds. For the testability statements in Theorem 20(e) and Table B1, I instead use the observed Boolean win/loss sequence as the method's input; this reflects that the judge observes outcomes, not an arbitrary internal strategy function. The value at `n = 0` is immaterial to either asymptotic statement.

9. **Uniform and non-uniform distributions (§B.20, Theorem 20(b)).** Uniformity means each question has probability `1 / card(Question)`. The “every other ν” assertion is formalized under the stated distribution assumption and the two game hypotheses: each answer table loses on some question, and each question can be singled out as the one that a table may lose.

10. **Theorem 20(e) and Table B1.** The positive lower-limit test is stated without an extra game assumption, as in the text. The “round can be won and lost” condition is placed only on the negative conclusions in Theorem 20(e). The first three rows of Table B1 use the observed win/loss sequence and assume that a round can be won and lost; the last two rows use their separate assumptions (at least two questions, and no question of probability one). For the upper-limit row, and for the impossibility of limit-testing unguessability and ν-stochasticity, the statement is given for arbitrary methods, matching “not verifiable even in the limit.” The certainty columns of the table are expressed for computable methods, as the table is about a machine judge.

11. **Reliability range (§B.21(b), §B.22(e)).** The threshold assertions are restricted to `0 ≤ p ≤ 1`, since reliability is a probability threshold. The trivial randomized verifier uses one fair coin toss and has yes-probability `1/2` independently of the respondent.

12. **Randomized natural-answer judges (§B.21(d)).** The appendix's existing `RandomizedMethod` has Boolean answer prefixes. To state the witness-format part of Theorem 21(d), I introduced a corresponding natural-answer randomized method, with verdicts depending on finite prefixes in `ℕ^ℕ` and finite coin prefixes. Its reliability is measured using the same fair-coin law on `Behaviour`. The separate `spec_21d_fails` states the probability-one singleton counterexample from the last sentence of Theorem 21(d).

13. **Theorem 21(e).** “The same sequences of tosses” is formalized as equality, for every respondent and every coin sequence, of the two eventual-yes conditions. The passive judge receives the respondent's ordinary finite Boolean prefix; the questioning judge receives the adaptive question-answer transcript.

14. **Theorem 22(c).** “Not by a method computable from x; nor is its opposite verifiable in this way” is represented by failure of `RelVerifiableInLimit` for both the relative-computability hypothesis and its complement.

15. **The true-sentence sequence (§B.22).** The computable enumeration `E.sentence` from `Challenge2.lean` is used directly. The behaviour answers each sentence with the Boolean truth value of its interpretation in the standard natural numbers. The hypothesis is the singleton containing that behaviour.

## Not done

- `spec_22d`: The supplied files define oracle computation through finite-prefix functionals (`OracleComputableFrom`) but do not define a coding/enumeration of oracle Turing machines, the Turing jump `x′`, the double jump `∅″`, or the highness relation `x′ ≥ₜ ∅″`. Giving a precise definition requires fixing such a machine numbering and its universal simulation; I have not replaced “high” with an unrelated property or an extra assumption.
- `spec_22d_halting`: The assertion that the halting problem is an example of a high oracle depends on the same missing concrete coding of the halting set and the Turing jump, so it is also left out.

---

## Common environment and provenance

Model: GPT-6 (ChatGPT). Sources used: the supplied task document, `Challenge.lean` as reproduced in its appendix, the supplied `Challenge2.lean`, `Challenge3.lean`, `Challenge4.lean`, `Challenge4b.lean`, and Mathlib concepts only. No web search, GitHub lookup, repository lookup, or external link opening was used.

Compilation: none of the Lean files was compiled. Lean 4 and `lake` were not available in the execution environment. The theorem bodies therefore remain in the requested `by sorry` form, and compiler compatibility has not been verified.

