# Ambiguities and formalization choices — version 2

This version uses only the supplied `vak-specifikacio-v2.md` excerpt and
Mathlib.  It does not consult the existing formalization or any repository.

1. **Finite behaviour prefixes.** The paper writes `ω↾n` without fixing a Lean
   representation.  I use `List Bool` for a prefix of a bit-valued behaviour
   and `List ℕ` for a prefix of a natural-number witness behaviour.  In each
   case the prefix contains exactly the values at indices below `n`.

2. **Computability.** A behaviour or finite-input method is called computable
   using Mathlib's `Computable`.  For predicates involving functions on finite
   data, I require `Primcodable` inputs/outputs rather than merely `Encodable`
   types.  This is important because Mathlib's `Computable` interface asks for
   `Primcodable` instances; the compiler feedback specifically exposed the
   missing instances for products and lists of question profiles.

3. **Testing in the limit and with certainty.** “From some point on” is
   represented by an eventual universal condition on all stages `n ≥ N`.
   “Says yes after finitely many steps” is represented by existence of at
   least one finite stage.  Effective refutation with certainty is effective
   verification with certainty of the complement, as in Appendix A.3.

4. **Theorem 9's two cases.** “The same holds if H is effectively refutable
   with certainty” is represented as a disjunction: H is either effectively
   verifiable in the limit or effectively refutable with certainty.  The
   latter is not replaced by limit-refutability.

5. **Continuum many behaviours.** I state the conclusion as
   `Cardinal.continuum ≤ Cardinal.mk H`.  The theorem's wording asserts at
   least continuum many elements; equality is not added as a separate
   conclusion.

6. **Theorem 14 and hyperarithmetical functions.** The text characterizes
   hyperarithmetical properties via lightface Δ¹₁ (Suslin–Kleene).  Mathlib
   does not provide a ready-made predicate for hyperarithmetical functions, so
   I define the graph of `f` to be Δ¹₁.  A Σ¹₁ set is represented as a
   projection of paths through a computable relation on finite natural-number
   prefixes.  The parameter is encoded in the first coordinate, so this is a
   parameter-free/lightface representation.  The chosen coding is intended to
   express the stated descriptive-set-theoretic characterization, not to
   introduce a stronger notion.

7. **Turing functionals and witness formats.** Mathlib's ordinary `Computable`
   and `Partrec` notions do not directly give a ready-made oracle functional
   acting on an arbitrary infinite sequence.  I therefore represent a Turing
   functional by a computable partial-output procedure on finite oracle
   prefixes.  The coherence condition says an output persists under every
   extension of the prefix.  Requiring every output coordinate of `f` to
   appear on some finite prefix expresses totality of `Φʸ` and equality to `f`.

8. **Question profiles versus joint questions.** A device's profile is a
   function `Fin d → Q`, assigning one local question to each device.  For a
   game sequence, I use a finite type `Question` of joint-question labels.
   This separates the set of valid joint questions from the ambient product
   of local question alphabets.  This matters for GHZ: its valid triples are
   only `(x, y, x ⊕ y)`, not all eight triples in `{0,1}³.  `ghzQuestionProfile`
   maps the pair `(x,y)` to precisely that valid triple.  CHSH is similarly
   represented by the pair `(x,y)`.

9. **Theorem 19(a), general game.** The assumptions “two or three devices,”
   finite question/answer sets, and “every table loses on at least one
   question” are explicit.  The input is a sequence of joint-question labels;
   a computable guesser sees precisely the finite list of previous labels.

10. **Theorem 19(a), separate GHZ devices.** The second sentence is stated
    separately as `spec_19a_GHZ`.  Each of the three device strategies receives
    only its own past local questions and its current local question.  The
    conclusion says that not all three strategy functions can be computable.
    A GHZ round is represented by `(x,y)` and the profile map supplies
    `(x,y,x ⊕ y)`.  This is a direct encoding of the four valid GHZ inputs.

11. **Theorem 19(b), CHSH and GHZ parenthetical.** The general one-question
    sacrifice condition is stated exactly as “for every question q, there is
    a table winning on every q' ≠ q.”  Separate condition theorems record
    that both CHSH and GHZ satisfy this condition (as well as the
    every-table-loses condition from Appendix A.7).  The two named
    specializations of Theorem 19(b) are also included, so the parenthetical
    is not left implicit in the generic statement.

12. **Randomized judge events.** Appendix A.6 assumes that each question and
    each verdict is an event.  Accordingly `RandomizedMethod` has a question
    function and a verdict function, and separately requires measurability of
    every fixed-transcript question event and verdict event.  It does not
    merely assume measurability of the eventual-settling event.  The latter
    is stated as a consequence in `settledYesEvent_measurable`, using the
    countable-union/countable-intersection closure of measurable sets.  The
    random source is a fair-coin probability measure on infinite bit
    sequences, with the usual cylinder probabilities.

13. **Randomized testing interface.** In `spec_21a`, the observed respondent
    behaviour is still represented by its finite bit prefixes, matching the
    passive-method testing definitions in Appendix A.3.  The randomized
    structure retains the question-event field to record the full event
    assumption of Appendix A.6.  A fully interactive transcript whose answers
    are indexed by adaptively chosen questions is not separately developed in
    this first-part file; Theorem 21(e), which explicitly discusses
    questioning judges, is outside the requested first-part scope.  This is a
    modeling boundary rather than a claim that the two interfaces are
    identical.

14. **Theorem 22(b), finite initial segment.** “A finite initial segment such
    that it says ‘yes’ to all its continuations” is read as a prefix `s` such
    that the method says yes on every finite extension `s ++ u`.  It is not
    weakened to saying yes on just one extension.

15. **Mathlib interfaces.** `Computable` is used for effective procedures,
    `Cardinal.continuum` for the cardinality threshold, and
    `MeasureTheory.Measure` / `MeasurableSet` for probability and events.
    `FirstOrder` is not needed in this first part: none of the selected
    statements formalizes the syntax or semantics of arithmetic theories.

16. **Scope.** The file contains Theorem 2, Theorem 9, Corollary 10 (including
    its `KK_f` consequence), Theorem 14's requested “exactly if” consequence
    for effectively refutable witness formats, Theorem 19(a) and (b),
    Theorem 21(a), and Theorem 22(a) and (b).  It does not start the second
    part.

## Model, sources, and compilation

- **Model:** GPT-6. A separate build/version identifier is not exposed.
- **Sources:** `vak-specifikacio-v2.md`, `visszajelzes-a-specifikacio-irojanak.md`,
  and Mathlib. No web search, GitHub, repository, or existing formalization
  was consulted.
- **Compilation:** not run. Neither `lean` nor `lake` is installed in this
  environment, so compatibility with Lean 4.37.1 / Mathlib v4.37.1 remains
  unverified.
