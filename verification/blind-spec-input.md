# Blind specification task, version 2

<!-- Róbertnek: ezt a fájlt egy új, üres munkamenetben add oda. A munkamenet ne lássa a kódtárhelyet, a játékot és a korábbi beszélgetéseket. A legjobb, ha nem Claude, hanem más cég modellje kapja. -->

You will write a formal specification in Lean 4 from the mathematical text below. Someone else has already formalized and proved these statements. Your specification will be used to check that work, so it must be independent of it.

## Rules

1. Work only from this file and from Mathlib. Do not search the web, GitHub or any repository for an existing formalization of this text. If you have seen one, say so and stop.
2. Write one file, `Challenge.lean`. It imports only Mathlib. It contains definitions and theorem statements. Every theorem ends in `:= by sorry`. No definition may contain `sorry`. No `axiom`, no `opaque`, no `native_decide`.
3. Say what the text says, not what you think is easier to prove. Do not add a hypothesis that the text does not state. If a statement seems false or incomplete as written, formalize it as written and report it.
4. Use Mathlib's own notions wherever they exist (`Computable`, `Partrec`, `Cardinal.continuum`, `MeasureTheory`, `FirstOrder`). If you define something that Mathlib has, explain why.
5. Keep it readable. A mathematician who knows little Lean must be able to follow it. Put a docstring above every definition and theorem: the sentence of the text it renders, quoted, and its section number.
6. Name the theorems `spec_2`, `spec_9`, `spec_14`, `spec_19a` and so on, after the numbers in the text.

## Order of work

**First part (required, at most 300 lines, at most 32 KiB):** Theorem 2; Theorem 9; Corollary 10; Theorem 14, the consequence "exactly if f is hyperarithmetical", for formats refutable with certainty; Theorem 19(a) and 19(b); Theorem 21(a); Theorem 22(a) and 22(b).

**Second part (separate files, `Challenge2.lean` and so on, each at most 1000 lines):** all the other numbered statements.

Stop after the first part and hand it over. The second part starts only when you are asked.

## What to hand over

1. `Challenge.lean`. It must compile with Lean 4.37.1 and Mathlib v4.37.1, with only `sorry` warnings. If you cannot run Lean, say so.
2. `ambiguities.md`: every place where the text allowed more than one reading, which reading you chose, and why. An empty list is suspicious.
3. A statement of which model and version you are, and which sources you used.

---

## Definitions (Appendix A of the paper)

### A.1 Behaviour, law, formal system

- **Behaviour.** We fix an enumeration of the questions and encode the answers as bits. A behaviour is a sequence ω ∈ {0,1}^ℕ, with finite initial segments ω↾n.
- **Law.** A probability measure (μ) on the space {0,1}^ℕ. A deterministic rule is a special case.
- **Formal system.** A theory F that contains elementary arithmetic, whose theorems can be enumerated algorithmically, and which is sound, that is, proves only true arithmetical statements.
- **Computability.** Understood in the sense of Turing (1936); on the basis of the Church–Turing thesis (Church, 1936; Turing, 1936) we identify it with producibility by a formal system.
- **Arithmetical questions.** σ₀, σ₁, … is a computable enumeration without repetition of the sentences of arithmetic, and ψ₀, ψ₁, … of the Π₁ sentences. The answer 1 means that the respondent asserts the sentence, the answer 0 that it does not. The absence of repetition is needed for the refutability of H4: with a repeating enumeration, a finite segment would not show that the respondent asserts neither a sentence nor its negation.

We separate three concepts:

| Concept | Notation | Definition |
|--------------------------------|--------------|------------------------------------------------------|
| Computable behaviour | K | There is a program that prints exactly ω. |
| Non-computable ability | KK_f | For a fixed non-computable function f: ℕ → {0,1}, ω gives the correct value of f on every question. |
| Law describable in L | Def_L | There is a finite L-formula that singles out exactly μ. |

### A.3 Concepts of testing

A method (M) assigns a verdict to every finite initial segment: “yes” or “no”. A hypothesis H (a set of behaviours) is

- **verifiable with certainty** if there is an M that says “yes” after finitely many steps when ω ∈ H, and never does so when ω ∉ H;
- **refutable with certainty** if its complement is verifiable with certainty;
- **verifiable in the limit** if there is an M such that ω ∈ H exactly when M says “yes” from some point on;
- **refutable in the limit** if its complement is verifiable in the limit;
- **decidable in the limit** if both hold.

If M may be an arbitrary function, we speak of *topological* testability; if M must be computable, of *effective* testability. Topologically, the hypotheses verifiable with certainty are exactly the open sets of Cantor space (Kelly, 1996, Chapter 4). What is not testable topologically is not testable effectively either.

### A.5 Closed trees and the ladder of abilities

A set C ⊆ {0,1}^ℕ is a **Π⁰₁ class** if there is a computable relation R such that ω ∈ C exactly when R(ω↾n) holds for every n. These are exactly the sets of branches of computable trees closed under initial segments. There are non-empty Π⁰₁ classes without a computable element (Jockusch and Soare, 1972).

The lowest rung of the ladder is that of computable properties. A property is **arithmetical** if it can be described in the language of arithmetic with finitely many quantifiers “for all” and “there exists”. By Post’s theorem these are exactly the properties that a machine can decide if it can query the halting problem, then the halting problem of that, and so on, on finitely many levels (Soare, 1987). The full truth of arithmetic is no longer of this kind (Tarski, 1936).

The **hyperarithmetical** properties continue this ladder: the queries may build on one another not only finitely many times but along a computable well-ordering (Sacks, 1990). A *well-ordering* is an ordering in which there is no infinite descending sequence. The natural numbers are of this kind, the integers are not, because the sequence −1, −2, −3, … decreases forever. By the Suslin–Kleene theorem the hyperarithmetical properties are exactly those that can be described both with a quantifier “there exists” and with a quantifier “for all” over infinite sequences (Δ¹₁; Sacks, 1990). The full truth of arithmetic is on the first rung above the finite levels, so it is hyperarithmetical. The lengths of computable well-orderings are named by numbers in Kleene’s notation system O; when reflection is iterated, these notations give the order of the steps (Feferman, 1962).

### A.6 Judges that ask questions, have an oracle or use randomness

**Questioning judge.** The questions are natural numbers. The judge consists of a questioning rule q, which gives the next question from the transcript so far, and a verdict function M, which says yes or no to every transcript. A respondent *without memory* is a function σ: ℕ → A. A respondent *with memory* is a function σ: ℕ^{<ℕ} → A whose answer depends on all questions so far. The concepts of testing refer to the transcript; in their effective versions q and M are computable.

**Judge with an oracle.** The judge may also freely read an x ∈ ℕ^ℕ. If x is not computable, the judge itself is not a machine. The notation χ ≤_T x means that χ is computable given x. In the notions relative to x, the method is computable from x.

**Judge using randomness.** Besides the answers so far, the judge also reads an infinite sequence of fair coin tosses. We assume that each of its questions and verdicts is an event, that is, has a probability; for a computable judge this is automatic. P_ω is the probability that for the respondent ω the judge finally settles on “yes”. The judge verifies H *with reliability p* if P_ω ≥ p when ω ∈ H, and P_ω ≤ 1 − p when ω ∉ H.

### A.7 Games and question sequences for separated devices

Two or three separated devices receive one question each per round, and do not see each other’s question. The number of questions and of possible answers is finite. In every round the **local model** fixes in advance, on the basis of the earlier questions, an answer table that gives the answer of every device to each of its possible own questions. A **game** says which table wins on which question. In the CHSH game (Clauser et al., 1969) the two devices receive questions x, y ∈ {0,1} and give answers a, b ∈ {0,1}; they win if a ⊕ b = x ∧ y. In the GHZ game (Mermin, 1990) the three devices receive the questions x, y and x ⊕ y, where x, y ∈ {0,1}, so only four question triples occur; with answers a, b, c ∈ {0,1} they win if a ⊕ b ⊕ c = x ∨ y. In both games every table loses on at least one question.

The question sequence z is **unguessable** if every computable guessing rule that guesses the next question from the earlier ones is right at least once.

Let ν be a probability distribution of the questions. The **classical value** of the game, c(G, ν), is the greatest winning probability that a fixed answer table achieves on a question drawn according to ν; with uniform questions this is 3/4 in the CHSH and the GHZ game. The input z is **ν-stochastic** if no computable rule that names a set of questions before each round, from the earlier questions, hits persistently less often than expected under ν: after n rounds the actual number of hits falls short of the expected number by at most o(n). The concept is related to the notion of randomness of Church (1940).

## Statements (Appendix B of the paper)

### B.1 Finite observation

**Theorem 1.** (a) For every non-empty hypothesis H that is verifiable with certainty there is a computable sequence ω′ such that ω′ ∈ H. (b) Consequently the property K can be neither verified nor refuted with certainty.

### B.2 The limit

**Theorem 2.** The property ¬K cannot be verified even in the limit, neither by a computable nor by a non-computable method.

### B.3 A formal limit on complexity

KC(x) is the length of the shortest program that prints x on a fixed universal machine (Kolmogorov, 1965).

**Theorem 3** (Chaitin, 1974, applied)**.** For every formal system F there is a constant c_F such that F proves the statement “KC(x) > c_F” for no specific sequence x. In particular, F proves of no observed data ω↾n that producing them requires a program longer than c_F bits.

### B.4 Randomness and ability

**Theorem 4.** (a) A sequence generated by a fair coin is non-computable with probability 1. (b) If a machine using randomness produces a sequence with positive probability, that sequence is computable. (c) For every non-computable f, the property KK_f (A.1) is not verifiable with certainty, and a machine using randomness realizes KK_f with probability 0.

The converse of part (b) is also true: a sequence is computable exactly if a machine using randomness produces it with positive probability. Random behaviour thus does not distinguish machine from non-machine: a machine that outputs the bits of a genuine random source almost certainly shows non-computable behaviour, yet it has no specific non-computable ability.

### B.5 Describable laws

**Theorem 5.** Let L be a fixed formal language for which the relation “the formula φ singles out the law μ” can be expressed in the metatheory (the language of arithmetic is an example). Then for all but countably many p ∈ [0, 1], the law of the coin with bias p cannot be described in L.

### B.6 Finite resolution

**Theorem 6.** Let μ be an arbitrary law, n ≥ 1 and ε > 0. Then there is a computable law μ' such that for the distributions of the first n observations

d_TV(μₙ, μ′ₙ) = ½ · Σ |μ(s) − μ′(s)| ≤ ε, the sum over all binary strings s of length n.

Hence for any event A about n observations |μ(A) − μ'(A)| ≤ ε. For the differences μ(s) − μ'(s) sum to 0, so the sums of their positive and of their negative terms are both d_TV in absolute value, and thus the absolute value of any partial sum over A is at most d_TV.

### B.7 Closed sets and their unions

**Lemma 7.** (a) If H is effectively verifiable in the limit, then H = ⋃ₛ Cₛ, where every Cₛ is a Π⁰₁ class. (b) If H is effectively refutable with certainty, then H is a Π⁰₁ class.

### B.8 The isolated branch

**Lemma 8.** If C ⊆ {0,1}^ℕ is a Π⁰₁ class and x is an isolated point of C (there is an initial segment σ such that C ∩ [σ] = {x}), then x is computable.

### B.9 The cardinality theorem

**Theorem 9.** Let H ⊆ {0,1}^ℕ be a non-empty hypothesis that excludes every machine (H ∩ K = ∅) and is effectively verifiable in the limit. Then H contains continuum many behaviours. The same holds if H is effectively refutable with certainty. The theorem is essentially a consequence of an observation of Kreisel from 1959, according to which every countable, non-empty Π⁰₁ class has a computable element (Cenzer, 1999).

### B.10 A single behaviour

**Corollary 10.** If a non-empty hypothesis that excludes every machine admits fewer than continuum many behaviours, then effectively it is neither verifiable in the limit nor refutable with certainty. In particular, for every non-computable f the property KK_f is not effectively verifiable even in the limit. For computable methods this strengthens Theorem 4(c).

### B.11 The halting questions

**Lemma 11.** Let T be the set of indices of true Π₁ sentences. T is not decidable, but its complement is enumerable.

### B.12 The four hypotheses

Let χ_T be the characteristic sequence of the set T.

- **H1** (Π₁ soundness): for every n, if ω(n) = 1, then ψₙ is true.
- **H2** (Π₁ completeness): for every n, if ψₙ is true, then ω(n) = 1.
- **H3** (Π₁ truth): H1 ∩ H2 = {χ_T}.
- **H4** (completeness): the set {σₙ : ω(n) = 1} is a complete, consistent extension of Peano arithmetic (PA).

**Proposition 12.** The effective testability of the four hypotheses is as given in Table 4. H4 is not empty.

**Table 4.** Testability of the four hypotheses by a machine judge from yes–no answers.

| Hypothesis | Excludes every machine | Refutable with certainty | Refutable in the limit | Verifiable in the limit |
|------------------------|----------------|----------------|----------------------|----------------------|
| H1: asserts only truths | no | yes | yes | yes |
| H2: asserts all truths | no | no | yes | no |
| H3: asserts exactly the truths | yes | no | yes | no |
| H4: complete and consistent | yes | yes | yes | yes |

### B.13 Witnesses for arithmetical truth

Here a behaviour is a sequence y ∈ ℕ^ℕ that encodes the answers and the witnesses. The proof of Lemma 7 does not use the finiteness of the alphabet, so it also holds in ℕ^ℕ. Conversely, the set of branches of a computable tree B ⊆ ℕ^{<ℕ} is effectively refutable with certainty: the method says “no” when the segment seen leaves B.

**Definition.** Let f: ℕ → ℕ. A *witness format* for f is a pair (Φ, H), where Φ is a Turing functional, H ⊆ ℕ^ℕ is a non-empty hypothesis, and for every y ∈ H, Φ^y is total and Φ^y = f.

**Tarski witnesses.** Consider the language of arithmetic built with the signs ¬, ∧ and ∃ (the other signs can be expressed with these), and a computable enumeration σ₀, σ₁, … of its sentences. To the n-th question the respondent gives a pair (tₙ, wₙ), where tₙ ∈ {0, 1} and wₙ ∈ ℕ. The hypothesis H5 consists of the behaviours for which the following hold for every n:

1. if σₙ is atomic, then tₙ is the truth value of σₙ;
2. if σₙ = ¬σₖ, then tₙ = 1 − tₖ;
3. if σₙ = σₖ ∧ σₗ, then tₙ = tₖ · tₗ;
4. if σₙ = ∃x τ(x) and tₙ = 1, then the answer to the sentence τ(wₙ) is 1, and for every m < wₙ the answer to the sentence τ(m) is 0; if tₙ = 0, then for every m the answer to the sentence τ(m) is 0;
5. if σₙ is not of the form ∃, or tₙ = 0, then wₙ = 0.

**Proposition 13.** H5 consists of a single element: the behaviour that gives the truth value of every sentence, and the smallest witness for the true existential sentences. H5 excludes every machine and is effectively refutable with certainty. The characteristic function χ_TA of true arithmetic thus has a witness format that is effectively refutable with certainty.

### B.14 The limit of certifiability

**Theorem 14 (the limit of certifiability).** Let f: ℕ → ℕ.

- (a) If f is hyperarithmetical, then it has a witness format in which H is effectively refutable with certainty.
- (b) If f is not hyperarithmetical, then it has no witness format in which H is Σ¹₁-definable without parameters. In particular, there is none in which H is effectively refutable with certainty or effectively verifiable in the limit.

Consequently, f has a witness format in which H is effectively refutable with certainty exactly if f is hyperarithmetical. Since a Π⁰₁ class is effectively verifiable in the limit and also Σ¹₁, the same characterization holds for formats verifiable in the limit and for Σ¹₁ formats.

### B.15 Well-orderings

**Corollary 15.** Let W be the set of those indices e for which the binary relation computed by φ_e is a well-ordering. W is Π¹₁-complete, so it is not Σ¹₁, hence not hyperarithmetical (Sacks, 1990); therefore the ability of the respondent to recognize which computable orderings are well-orderings has, in any witness format, no version that is effectively refutable with certainty or verifiable in the limit. The same holds for the recognition of Kleene’s notation system O, because O is also Π¹₁-complete (Sacks, 1990).

### B.16 Questioning judge, respondent without memory

**Theorem 16 (respondent without memory).** A hypothesis H is verifiable with certainty, verifiable in the limit, or refutable with certainty by a questioning judge exactly if it is so by a passive observer. This holds both for arbitrary and for computable judges. Consequently Theorems 1 and 2, Theorem 9, Corollary 10 and Theorem 14 also hold for questioning judges.

### B.17 Questioning judge, respondent with memory

**Theorem 17 (respondent with memory).** Let q be an arbitrary questioning rule and A = {0, 1}.

(a) For every respondent σ there is a non-computable σ′ that gives the same transcript for the questions of q. Therefore there is no verdict based on the transcript that singles out exactly the non-computable respondents, and no single respondent can be singled out from the transcript.

(b) There is no verdict function M that settles on yes for no computable respondent but settles on yes for every respondent whose sequence of answers is non-computable.

(c) Theorem 2 also holds if the judge may restart the respondent and can thus reach every branch of the tree of conversations.

Part (a) of Theorem 1, Theorem 9 and Theorem 14 remain true for hypotheses about the transcript with respondents that have memory; Theorem 14 also in its limit form.

### B.18 Judge with an oracle

**Proposition 18.**

(a) A hypothesis is verifiable with certainty, verifiable in the limit, or refutable with certainty by some method exactly if it is so effectively relative to a suitable x (Moschovakis, 2009, 3E.4).

(b) Theorem 2 holds for every x: a judge with an oracle does not verify non-computability in the limit either. Nor does any method verify in the limit the property “not computable from x”.

(c) With yes–no answers the hypothesis {χ} is refutable with certainty, or verifiable in the limit, relative to x exactly if χ ≤_T x. Theorem 9 also holds relative to x for hypotheses that contain no sequence computable from x.

(d) The function f has a witness format that is effectively refutable with certainty or verifiable in the limit relative to x exactly if f is hyperarithmetical in x (Moschovakis, 2009, 4A.8; Kihara, Marcone and Pauly, 2020, Corollary 3.4). Thus every f is certifiable for a judge with a suitable oracle, including the recognition of Kleene’s O.

(e) For unbounded answers (c) does not hold: the behaviour y* of Proposition 13 is refutable with certainty for every x, although it is not computable (Moschovakis, 2009, 3E.16).

### B.19 Separated devices, perfect play

**Theorem 19.** Let G be a game in which every table loses on at least one question (A.7).

(a) If the input z is unguessable and a local model wins every round on z, then the model is not computable. In the GHZ game this is also true of three separate devices: they cannot all be machines.

(b) If for every question of G there is a table that wins on all the others (this holds for the CHSH and the GHZ game), then a computable local model that wins every round on z exists exactly if z is not unguessable.

(c) If every question is won by at least one table, then for every input there is a local, in general non-computable model that wins every round. This condition is also necessary. In that case there is also a computable, non-local model that sees the full question and always wins.

(d) If there are at least two questions, the unguessable input is not computable, and that an input is unguessable cannot be verified even in the limit.

(e) The hypothesis that the devices win every round is effectively refutable with certainty.

**Probabilistic version.** If the questions are drawn independently, from the same distribution in every round, and every question has positive probability in it, the input is unguessable with probability 1. The condition of a common distribution cannot be dropped: if the probability of some question decreases fast enough from round to round, then with positive probability the rule that always guesses this question never hits. So with probability 1 no computable local model wins every round, not even one chosen afterwards with knowledge of the input. The usual Bell argument is related: a local model fixed in advance, machine or not, loses with probability 1.

### B.20 Separated devices, winning rate

**Theorem 20.** Let G be a game with finitely many questions and ν a distribution of the questions (A.7).

(a) If z is ν-stochastic and the upper limit of the winning rate of a local model on z is greater than c(G, ν), then the model is not computable.

(b) Let G satisfy the condition of Theorem 19 and of part 19(b), as the CHSH and the GHZ game do. For uniform ν, some computable local model exceeds the classical value on z exactly if z is not ν-stochastic. For every other ν there is an input on which this equivalence fails.

(c) If the questions are drawn independently according to ν, the input is ν-stochastic with probability 1. A local model fixed in advance, machine or not, exceeds the classical value by at least ε after n rounds with probability at most exp(−ε²n/4) (0 ≤ ε ≤ 2).

(d) If no question has probability 1, the ν-stochastic input is not computable, and no method verifies in the limit that an input is ν-stochastic.

(e) Let c be rational, 0 ≤ c < 1. The hypothesis that the lower limit of the winning rate is greater than c is effectively verifiable in the limit. If a round can be won and can also be lost, this hypothesis is not refutable in the limit, and can be neither verified nor refuted with certainty. Formulated with the upper limit it is not verifiable even in the limit.

**Table B1.** What can the judge check in Bell-type certification? In the first three rows we assume that a round can be won and can also be lost, in the last two that there are at least two questions and that no question has probability 1, respectively.

| Hypothesis | Verifiable with certainty | Refutable with certainty | Verifiable in the limit |
|----------------------------------|----------------------|----------------------|----------------------|
| they win every round | no | yes | yes |
| the lower limit of the winning rate is > c | no | no | yes |
| the upper limit of the winning rate is > c | no | no | no |
| the input is unguessable | no | no | no |
| the input is ν-stochastic | no | no | no |

### B.21 Judge using randomness

**Theorem 21.**

(a) If there are a < b such that P_ω ≥ b for every ω ∈ H and P_ω ≤ a for every ω ∉ H, then H is verifiable in the limit without randomness as well. If the judge is computable, then effectively so.

(b) ¬K can be verified with reliability p exactly if p ≤ 1/2. This case is empty: for p ≤ 1/2 a single coin toss, without looking at the answers, verifies every hypothesis with reliability p.

(c) There is a computable judge for which P_ω = 1 exactly when ω is not computable. In general, there is a judge for H with P_ω = 1 exactly on the elements of H if and only if H is an intersection of countably many hypotheses verifiable in the limit.

(d) Theorem 9, Corollary 10 and Theorem 14 also hold for computable judges using randomness if their reliability is p > 1/2. For verification with probability 1 in the sense of (c), Theorem 9 does not hold: there is a non-computable χ for which {χ} can be verified in this way by a computable judge.

(e) For respondents without memory all this is also true of questioning judges: for every questioning judge that uses randomness there is a passive judge that settles on “yes” for exactly the same sequences of tosses.

### B.22 The “machine” direction

**Theorem 22.**

(a) K is verifiable in the limit by some non-computable method.

(b) K is not effectively verifiable in the limit. Moreover, if a computable method settles on “yes” for every computable respondent, then there is a finite initial segment such that it says “yes” to all its continuations.

(c) Let x be an arbitrary oracle. The hypothesis that the respondent is computable from x is verifiable in the limit, but not by a method computable from x; nor is its opposite verifiable in this way.

(d) K is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥_T ∅″. The halting problem is an example.

(e) By a computable judge using randomness, K can be verified with reliability p exactly if p ≤ 1/2, and it cannot be verified even with probability 1. The hypothesis ¬K, by contrast, can be verified by a computable judge with probability 1 (Theorem 21(c)).

**The sequence of true sentences.** Without witnesses, the hypothesis that the respondent asserts exactly the true sentences of arithmetic is effectively refutable in the limit, but effectively it is neither refutable with certainty nor verifiable in the limit. A non-computable method refutes it with certainty (Kelly, 1996, Propositions 7.13, 7.15 and 7.18) and, like the method of part (a), also verifies it in the limit, because the hypothesis admits a single behaviour.
