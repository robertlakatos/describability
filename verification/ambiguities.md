# Ambiguities and formalization choices

This file records the choices made in `Challenge.lean`.  The only source used
for the mathematical content was the supplied paper excerpt; the only Lean
library import is `Mathlib`.

1. **Finite transcripts.** The paper speaks of finite initial segments without
   fixing a Lean representation.  I represented them by `List Bool` (or
     `List ℕ` for natural-number behaviours) and used the first `n` values as
     the prefix.  This preserves the stated stage-by-stage semantics.

2. **Computable methods.** “Effective” means that the corresponding function
   on finite transcripts satisfies Mathlib's `Computable` predicate.  A
   non-computable method is an arbitrary function on finite transcripts.

3. **Theorem 9's two alternatives.** The sentence “The same holds if H is
   effectively refutable with certainty” is represented by a disjunction
   between effective verifiability in the limit and effective refutability
   with certainty.  The latter means effective verification of the complement,
   matching Appendix A.3.

4. **Cardinality.** “Contains continuum many behaviours” is stated as
   `Cardinal.continuum ≤ Cardinal.mk H`, rather than equality.  Since `H` is a
   subset of Cantor space, this expresses the lower bound intended by the
   text without adding a separate upper-bound theorem about Cantor space.

5. **Theorem 14 and hyperarithmetical functions.** Mathlib does not supply a
   standard predicate for hyperarithmetical functions.  I used the
   Suslin–Kleene characterization explicitly mentioned in Appendix A.5:
   a set is lightface Δ¹₁ when it and its complement are projections of
   branches through computable trees.  A function is called
   `Hyperarithmetical` when its graph is Δ¹₁.  This is the graph version of
   the stated Δ¹₁ characterization, not a new proof-theoretic definition.

6. **Turing functionals and witness formats.** To avoid treating an arbitrary
   function on infinite sequences as a computable oracle machine, a
   `TuringFunctional` is represented by a computable partial-output procedure
   on finite oracle prefixes.  Its coherence field says that an output, once
   produced, is preserved by longer prefixes.  A witness format requires
   every coordinate of `f` to be produced from some finite prefix for every
   behaviour in its nonempty hypothesis.  This spells out the finite-use
   content of “Φ^y is total and Φ^y = f”.  Mathlib's `Partrec` packages
   ordinary partial recursive computation, but does not directly provide an
   oracle-functional interface over an arbitrary infinite sequence; hence
   this finite-oracle structure.  `Computable` is used for its finite-input
   program component.

7. **Separated devices.** A question profile is a function assigning one
   question to each device, and a table assigns each device an answer for each
   of its own questions.  A local model is a function from the list of prior
   question profiles to such a table.  The device count is restricted to two
   or three, as in Appendix A.7.  “A table that wins on all the others” is
   formalized as winning on every question profile other than the specified
   one; its outcome on that one is left unrestricted, as the text says.

8. **Unguessability.** The guessing rule receives exactly the list of earlier
   question profiles and outputs a guess for the next profile.  “Right at
   least once” is expressed by existence of a round at which that guess
   matches the actual profile.

9. **Randomized judges.** The coin source is a probability measure on infinite
   Boolean sequences whose finite cylinders have probability `2⁻ⁿ`.  The
   event that the judge eventually settles on yes is required to be measurable,
   reflecting Appendix A.6's explicit event assumption.  A computable
   randomized judge is represented by a computable finite-oracle procedure
   that produces each verdict after reading a finite coin prefix.  The
   probability `P_ω` is the measure of the event that the verdict is
   eventually yes.  Probabilities and thresholds are expressed in
   real numbers, matching the paper's probability thresholds; the underlying
   Mathlib measure value is converted from `ℝ≥0∞` with `toReal`.

10. **Theorem 22(b)'s final clause.** “A finite initial segment such that it
    says ‘yes’ to all its continuations” is read as a finite string `s` such
    that the method says yes on every finite extension `t` of `s`.  This is
    the uniform-cone reading, not merely the assertion that the method says
    yes once on some finite string.

11. **Device/game finiteness.** The question and answer types are assumed
    finite and encodable.  The finiteness is part of the paper's game setup;
    encodability is the Lean condition needed to state computability of
    guessing rules and local models.

12. **Other Mathlib interfaces.** `FirstOrder` syntax is not needed for this
    first-part selection: none of its requested statements formalizes a
    first-order theory or quantifies over codes of arithmetic sentences.
    `MeasureTheory`, `Computable`, and `Cardinal.continuum` are used where the
    selected statements require probability, effectiveness, and cardinality.

13. **Scope.** Only the first-part statements requested in the source were
    included: Theorem 2; Theorem 9; Corollary 10; the “exactly if” consequence
    of Theorem 14 for effectively refutable witness formats; Theorem 19(a),
    19(b), 21(a), 22(a), and 22(b).  No second-part statements were added.
