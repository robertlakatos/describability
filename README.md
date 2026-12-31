# Shadows and Objects: Observational Limits on Producibility by Turing Machines, machine-checked

*English · [Magyar változat](README.hu.md)*

<p align="center">
  <a href="https://describability.netlify.app/?lang=en"><img src="assets/cover-en.png" width="820" alt="Human or machine? A girl with a lantern stands before a yellow veil with two shadows on it. Play the game in your browser."></a>
</p>

> **[Play the game: Human or machine?](https://describability.netlify.app/?lang=en)** Fourteen short trials in a tale turn the results of the paper into something you can try. At the end of each night you find the theorems behind it and their Lean names. The game illustrates the results; it is not part of the proofs.

[![Lean Action CI](https://github.com/robertlakatos/describability/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/robertlakatos/describability/actions/workflows/lean_action_ci.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25763883-blue)](https://doi.org/10.5281/zenodo.25763883)

This project checks the results of the paper ["Shadows and Objects: Observational Limits on
Producibility by Turing Machines"](https://doi.org/10.5281/zenodo.25763883) (Hungarian title: „Árnyékok és tárgyak: a Turing-géppel való
előállíthatóság megfigyelési határai”) in the [Lean 4](https://lean-lang.org/) theorem prover, building on the
[Mathlib](https://github.com/leanprover-community/mathlib4) library. Every numbered theorem,
lemma, proposition and corollary of the paper is formalized, without assumed hypotheses and
without `sorry`, and so are the unnumbered statements and background claims that come with a
proof. Besides the Lean kernel, two independent checkers accept the proofs. The equivalence of
the definitional choices with the textbook form is also proved (Kleene's normal form theorem, the
Suslin–Kleene theorem, the equivalence of the PA calculus with textbook PA). What is not
formalized (one literature reference of the paper and the choice of machine model) is listed in
Section 5 below. The repository name (`describability`) is historical: it comes from an earlier title
of the paper.

A detailed round-by-round work log and the justification of every deviation (in Hungarian): [`REPORT.md`](REPORT.md).

---

## 1. The problem

The question of the paper: **can it be tested from a system's behavioural data that the system is
not a Turing machine?** The question is the observational side of the debate on mechanism (Lucas,
Penrose, Gödel's disjunction). It does not ask what a mind can prove, but what we can learn from
finite observations about whether a behaviour can be produced by a formal system.

**The model.**

- **Behaviour.** The infinite sequence of answers given to a fixed enumeration of questions,
  ω ∈ {0,1}^ℕ. With certificates: y ∈ ℕ^ℕ.
- **Observation.** A finite initial segment, ω↾n.
- **Hypothesis.** A set H of behaviours, for example "the agent asserts exactly the true
  Π₁-sentences".
- **Testing method.** A function M on finite initial segments that says "yes" or "no". The
  paper studies two classes: arbitrary methods (Section 3.1) and computable methods (from Section 3.2 on).
- **Testability notions** (Kelly's hierarchy):
  - *surely verifiable:* ω ∈ H ⇔ M says "yes" at some point;
  - *surely refutable:* the complement is surely verifiable;
  - *verifiable in the limit:* ω ∈ H ⇔ M always says "yes" after some time;
  - *refutable in the limit:* the complement is verifiable in the limit.

  If M is computable, the notion is *effective*.
- **Excludes all machines.** No element of H is a computable sequence (H ∩ K = ∅).

**The two groups of results.**

1. *Negative results.*
   - Finite observation can neither verify nor refute computability.
   - Non-computability is not verifiable even in the limit.
   - A sound formal system cannot prove the complexity of any data sequence above a bound
     characteristic of it (Chaitin).
   - Randomness can yield non-computable behaviour, but not non-computable capability.
2. *Sharpening the boundary.*
   - Even with a computable tester there are surely refutable hypotheses that exclude all
     machines, for example "the agent's answers form a complete, consistent extension of PA".
   - With yes–no answers every such hypothesis admits continuum many behaviours
     (Theorem 9). Hence prescribing a single non-computable behaviour is not verifiable even
     in the limit.
   - If the agent also provides certificates, the boundary shifts. Every arithmetical
     capability can be certified by a surely refutable hypothesis (Proposition 13 and Theorem 14).
   - A non-hyperarithmetic capability, however, cannot be certified this way in any format
     (14(b), Corollary 15).
   - Conversely, every hyperarithmetic capability can be certified by an effectively surely
     refutable hypothesis (Theorem 14(a); a known result, see "Provenance of the results"). So the boundary is exactly the hyperarithmetic functions.

---

## 2. What we proved

The table below maps every numbered result of the paper to its Lean theorem. The theorem names
are in the `Describability` namespace; the Cantor space part is in the
`Describability.CantorSpace` namespace.

Section and table numbers in this README are those of the published version 1.0 of the paper
([doi:10.5281/zenodo.25763883](https://doi.org/10.5281/zenodo.25763883)); "B.9" is a section of its
Appendix B, where the exact statement stands. The number after "B." is the number of the statement. Three
terms differ: the paper says "verifiable (refutable) with certainty" for *surely* verifiable
(refutable), "witness" for *certificate*, and "witness format" for *certification format*. The comments
in the Lean files follow the numbering of earlier drafts; see "Section numbers in the Lean comments"
below.

### Theorems 1–6: the basic limits of observation (Section 3.1; exact statements: B.1–B.6)

| In the paper | Content | Lean | File |
| --- | --- | --- | --- |
| Theorem 1(a) | Every nonempty, surely verifiable hypothesis has a computable element | `thm1a_computable` | `Thm2.lean` |
| Theorem 1(b) | K is neither surely verifiable nor surely refutable (with arbitrary methods) | `thm1b` | `Thm2.lean` |
| Theorem 2 | ¬K (non-computable) is not verifiable even in the limit | `thm2` | `Thm2.lean` |
| Theorem 3 | Chaitin: there is c_F above which F proves KC(x) > c_F for no x | `thm3`, `thm3_data`; with bit length: `thm3_bits`, `thm3_bits_data`; for every additively optimal machine (the usual KC): `thm3_optimal`, `thm3_optimal_data`, `optimal_univ` | `Chaitin.lean`, `ChaitinOptimal.lean` |
| Theorem 4(a) | The fair coin yields a non-computable sequence with probability 1 | `thm4a`, `thm4a_ae` | `Coin.lean` |
| Theorem 4(b) | Whatever a machine using randomness produces with positive probability is computable | `thm4b`; the converse: `thm4b_converse` | `Thm4bc.lean` |
| Theorem 4(c) | For non-computable f, KK_f is not surely verifiable, and a machine using randomness realizes it with probability 0 | `thm4c` | `Thm4bc.lean` |
| Theorem 5 | With countably many exceptions, no coin law of bias p can be described in a fixed formal language | `thm5` | `Coin.lean` |
| Theorem 6 | For every law, n and ε > 0 there is a computable law whose first n observations are within total variation distance at most ε | `thm6`, `thm6_event` | `FiniteRes.lean` |

### Statements 7–12: computable testers (Section 3.2; exact statements: B.7–B.12)

| In the paper | Content | Lean | File |
| --- | --- | --- | --- |
| Lemma 7(a), (b) | An eff. verifiable in the limit H is a union of Π⁰₁-classes; an eff. surely refutable H is itself a Π⁰₁-class | `lemma7a`, `lemma7b` | `Thm9.lean` |
| Lemma 8 | An isolated point of a computable Π⁰₁-class is computable | `lemma8`; for a finite alphabet `Alphabet.lemma8_fin` | `Lemma8.lean`, `FiniteAlphabet.lean` |
| Theorem 9 | A nonempty H that excludes machines and is eff. verifiable in the limit or surely refutable has the cardinality of the continuum | `thm9_limit`, `thm9_refutable`; for a finite alphabet `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `Thm9.lean`, `FiniteAlphabet.lean` |
| Corollary 10 | An H of cardinality less than the continuum that excludes machines is neither effectively verifiable nor effectively refutable | `cor10`, `cor10_singleton` | `Thm9.lean` |
| Lemma 11 | The set T of true Π₁-sentences is not decidable; the false ones are enumerable | `lemma11a`, `lemma11b`; the complement of T is computably enumerable: `lemma11_compl_re`; for an arbitrary enumeration `Pi1Enum.lemma11a`, `Pi1Enum.lemma11b` | `Lemma11.lean`, `Enumerations.lean` |
| Proposition 12, H1 | Π₁-soundness | `prop12_H1_arith`, `Pi1Enum.prop12_H1` | `Prop12.lean`, `Lemma11.lean`, `Enumerations.lean` |
| Proposition 12, H2 | Π₁-completeness | `prop12_H2_arith`, `Pi1Enum.prop12_H2` | `Prop12H2.lean`, `Enumerations.lean` |
| Proposition 12, H3 | Π₁-truth, H3 = {χ_T} | `prop12_H3_arith`, `Pi1Enum.prop12_H3` | `Prop12.lean`, `Lemma11.lean`, `Enumerations.lean` |
| Proposition 12, H4 | Complete, consistent extensions of PA | `prop12_H4`; with the σ-enumeration `SentEnum.prop12_H4P` | `Prop12H4.lean`, `Reindexing.lean` |

The `Pi1Enum.*` theorems are about an *arbitrary* computable enumeration of the Π₁-sentences that
lists every Π₁-sentence (the paper's "a fixed computable enumeration"), and the `SentEnum.*`
theorems are about an arbitrary computable, repetition-free enumeration of the sentences.

The table of Proposition 12 (Table 4 of the paper), as the Lean theorems state it:

| | excludes all machines | eff. surely refutable | eff. refutable in the limit | eff. verifiable in the limit |
| --- | --- | --- | --- | --- |
| H1 | no | yes | yes | yes |
| H2 | no | no | yes | no |
| H3 | yes | no | yes | no |
| H4 | yes | yes | yes | yes |

### Statements 13–15: certificates (Section 3.3; exact statements: B.13–B.15)

| In the paper | Content | Lean | File |
| --- | --- | --- | --- |
| Proposition 13 | H5, given by Tarski witnesses, is a singleton, eff. surely refutable, and excludes all machines; χ_TA has such a format | `prop13_singleton`, `prop13_refutable`, `prop13_excludes`, `prop13_format`; in the paper's representation (y ∈ ℕ^ℕ, σ-enumeration) `SentEnum.H5P_eq_singleton`, `prop13_refutableP`, `prop13_excludesP`, `prop13_formatP` | `Prop13.lean`, `Arith.lean`, `Tarski.lean`, `Reindexing.lean` |
| Theorem 14(a) | Every hyperarithmetic f has an eff. surely refutable certification format | `thm14_converse` | `Thm14Converse.lean` |
| Theorem 14(b) | A non-hyperarithmetic f has no format with a Σ¹₁ (hence eff. surely refutable or verifiable in the limit) hypothesis | `thm14b`, `thm14b_special` | `Hyp1.lean` |
| Theorem 14, the characterization after (b) | f is hyperarithmetic ⇔ it has an eff. surely refutable format; the same for formats verifiable in the limit and for Σ¹₁ formats | `thm14_iff`, `thm14_iff_limit`, `thm14_iff_sigma11` | `Thm14Converse.lean`, `PaperSupplement.lean` |
| B.14, the arithmetical case (in the proof of (a)) | For an arithmetical f the hypothesis H5 itself gives such a format | `thm14a`; in the paper's representation `SentEnum.thm14aP` | `Prop13.lean`, `Reindexing.lean` |
| Corollary 15, W | Recognizing computable well-orderings has no such format | `cor15` | `Hyp2.lean` |
| Corollary 15, O | Neither does recognizing Kleene's O | `cor15_O` | `Hyp3.lean` |

### Unnumbered but proved statements

| In the paper | Lean | File |
| --- | --- | --- |
| B.12: H4 (complete extensions of PA) has the cardinality of the continuum | `H4_card` | `Remarks.lean` |
| B.12: H3 = H1 ∩ H2 = {χ_T} | `H3_eq_inter` | `Remarks.lean` |
| B.12: H2 and H3 are topologically closed, surely refutable by a non-computable method | `H2_closed_refutable`, `H3_closed_refutable` | `Remarks.lean` |
| B.13: if f is not computable, the hypothesis of each of its formats excludes machines | `certFormat_excludes` | `Remarks.lean` |
| B.9, "The role of the answer format": Theorem 9 fails for unbounded answers (halting-time counterexample) | `unbounded_counterexample` | `Remarks.lean` |
| B.13: χ_TA is not computable (by reduction to the halting problem, as in the paper) | `chiTA_not_computable` | `Arith.lean` |
| A.5, C.3: arithmetical truth is not definable (Tarski) | `tarski_undefinability`, `tarski_TA_not_definable` | `Undefinability.lean` |
| A.3: surely verifiable = open (both directions); the topological limits also hold for effective methods | `surelyVerifiable_iff_isOpen`, `surelyVerifiable_of_eff`, `limitVerifiable_of_eff` | `Background.lean` |
| A.5: Π⁰₁-classes = sets of paths of computable trees; there is a nonempty Π⁰₁-class with no computable element | `pi01_iff_tree`, `exists_pi01_no_computable` | `Background.lean` |
| B.13: Lemma 7 in ℕ^ℕ; Π⁰₁ ⇔ eff. surely refutable | `lemma7a_N`, `lemma7b_N`, `effSurelyRefutableN_iff_pi01` | `Background.lean` |
| B.9, "The role of the answer format": Lemma 8 and Theorem 9 for a finite alphabet | `Alphabet.lemma8_fin`, `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `FiniteAlphabet.lean` |
| C.2: a Π₁ quantifier block can be contracted to a single ∀ | `pi1_block` | `Enumerations.lean` |
| B.12: H4 has the cardinality of the continuum with the σ-enumeration too | `SentEnum.H4P_card` | `Reindexing.lean` |
| B.14: every arithmetical function is hyperarithmetic (the format from H5 together with 14(b)) | `hyperarithmetic_of_arithmetic` | `Hyp1.lean` |
| B.15, C.3: W and O are Π¹₁-complete (Π¹₁-hard and in Π¹₁) | `pi11_complete_W`, `pi11_complete_O` | `Hyp3.lean`, `Pi11Complete.lean` |

### Equivalence of the definitional choices with the textbook form (C.2, C.3)

| Statement | Lean | File |
| --- | --- | --- |
| Kleene's normal form theorem: Σ¹₁ in normal form = definable by a Σ¹₁-formula (for sets and for sets of behaviours) | `Normal.kleene_normal_form`, `Normal.kleene_normal_form_cl` | `NormalForm2.lean` |
| Suslin–Kleene: the graph of f is Δ¹₁ ⇔ f ≤_T H(a) for some a ∈ O | `Hyper.suslin_kleene` | `Hyperarithmetic5.lean` |
| Σ¹₁ boundedness theorem | `Hyper.boundedness` | `Hyperarithmetic3.lean` |
| The project's PA calculus and textbook Hilbert-style PA prove the same sentences | `PAEquiv.pa_equivalence` | `PAEquiv5.lean` |

### Theorems 16–22 (Sections 3.4–3.6; exact statements: B.16–B.22)

| In the paper | Content | Lean |
| --- | --- | --- |
| Theorem 16 | A questioning judge can test about a memoryless respondent exactly what a passive observer can | `intSurelyVerifiable_iff`, `intLimitVerifiable_iff`, `intEffSurelyVerifiable_iff`, `intEffSurelyRefutable_iff`, `intEffLimitVerifiable_iff`, `int_thm1a` … `int_thm14_iff` |
| Theorem 17 | Respondents with memory; judges who may restart the respondent | `memory_invisible`, `memory_global`, `memory_singleton`, `memory_thm2`, `rewind_thm2`; after the theorem `memory_thm1a`, `memory_thm9_limit`, `memory_thm9_refutable`, `memory_thm14_iff`, `memory_thm14_iff_limit` |
| Proposition 18 | A judge with an oracle; (d) for Kleene's O: `oracle_goes_beyond_chiO`; (e) for the behaviour y* of Proposition 13: `baire_gap_yStar` | `surely_iff_exists_oracle` … `baire_gap_nat` (table B) |
| Theorem 19 | Bell-type certification with perfect play | table C; exact form of (c): `local_wins_iff` |
| Theorem 20 | The same with a rate of won rounds | table E |
| Theorem 21 | A judge who uses randomness; Corollary 10 in full: `random_cor10` | table D |
| Theorem 22 | The "machine" direction: K and the hypothesis "computable from x"; after the theorem, the sequence of true sentences: `Lucas.lucas` | `K_limitVerifiable`, `exists_cone`, `K_not_effLimitVerifiable`, `same_kind`, `effTwoSided_K_iff`, `K_not_effAlmostSure`, `almostSure_asymmetry`, `HighOracle.K_effLimitVerifiableRel_iff`, `HighOracle.K_verifiable_from_halting` |
| Table B1 | The cells not covered by Theorems 19–20 | `wins_not_surelyVerifiable`, `wins_effLimitVerifiable`, `rateSup_not_surely`, `unguessable_not_surely`, `stochastic_not_surely` |

**Hypotheses that the formalization brought to light.** Eight conditions were missing from an earlier,
unpublished draft of the paper; the comparison with the Lean statements showed that they are needed,
because without them the sentence is false in a degenerate case. The published version 1.0 states all
eight.

| Statement | Hypothesis | Where the published paper states it | Why it is needed |
| --- | --- | --- | --- |
| Theorem 4(c), Corollary 10, KK_f | f takes only the values 0 and 1 | A.1 | otherwise KK_f is empty |
| Proposition 12, H4 | the enumeration of the sentences has no repetitions | A.1 | with repetitions, no finite segment shows that a sentence is never asserted |
| Proposition 18(c), last sentence | H contains nothing computable from x | B.18 (c) | "excludes every machine" alone is not enough: H = {x} for a non-computable 0–1 sequence x |
| Theorems 19 and 20 | finitely many questions and answers | A.7 | the conclusion of 19(a) can fail for infinitely many |
| Theorem 19(c) | every question is won by some table | B.19 (c) | `local_wins_iff` (exact), `local_wins_fails` (counterexample) |
| Theorem 19(d) | at least two questions | B.19 (d) | `unguessable_one_question` (counterexample) |
| Theorem 20(e), negative parts | a round can be won and can be lost | B.20 (e) | otherwise the rate is constant |
| Theorem 21(e) | the choice of each question is an event, too | A.6 | `MeasurableRule` in `exists_passive` |

### Section numbers in the Lean comments

The comments in the Lean files follow the numbering of earlier, unpublished drafts; the numbers of the
statements (1–22) are the same. The corresponding places in the published version:

| In the comments | Content | Published: result | Published: exact statement |
| --- | --- | --- | --- |
| Sections 2.2, 2.3 | the model, the hypothesis K | 2.1 | A.1 |
| Section 2.4 | concepts of testing | 2.2 | A.3 |
| Section 2.5 | Π⁰₁ classes; the fixed universal machine (`ChaitinOptimal.lean`) | 2.3 | A.5; B.3 |
| Section 3, Sections 3.1–3.6 | Theorems 1–6 | 3.1 | B.1–B.6 |
| Sections 4.1–4.3 | Statements 7–12 | 3.2 | B.7–B.12 |
| Section 4.4 | Statements 13–15, certificates | 3.3 | B.13–B.15 |
| 5.3, first direction; 4.5 in `GameCore.lean` | Theorems 16–17 | 3.4 | B.16–B.17 |
| 5.3, second direction; 4.6 | Proposition 18 | 3.4 | B.18 |
| 5.3, third direction; 4.7 | Theorems 19–20 | 3.5 | B.19–B.20 |
| 4.5 and 5.8 in `RandomJudge.lean` and `RandomInteractive.lean`; 4.8 | Theorem 21 | 3.6 | B.21 |
| 5.8 in `BellStat.lean` and `BellStatRandom.lean` | Theorem 20 | 3.5 | B.20 |
| `MachineSide.lean`, `HighOracle.lean`, `Lucas.lean` (no section number) | Theorem 22 | 3.6 | B.22 |
| Theorem 14(a) in `Prop13.lean`, `Hyp1.lean`, `Reindexing.lean` | certificates for arithmetical f | 3.3 | B.14, in the proof of (a) |
| "converse of 14(b)" | certificates for hyperarithmetic f | 3.3 | B.14, Theorem 14(a) |
| Table 2 | the four hypotheses | Table 4 | B.12 |
| Table 3 | what the judge can check | – | Table B1 |
| Table A1 | the Lean counterparts | – | C.1 |
| Appendix B.10 | the inspector who throws dice | – | E.10 |

### Statements 16–19: questioning judges, oracles, separated devices (Sections 3.4–3.5)

The label of every row is "machine-proved"; the last column adds what our literature search found.
"No precedent found" means only that: we do not know whether the statement is new.

**A. Interactive observation** (B.16–B.17; `Interactive.lean`). The judge chooses each question from the
transcript so far. A memoryless respondent is σ : ℕ → α; a respondent with memory answers from the
list of all questions asked so far.

| Content | Lean | Literature |
| --- | --- | --- |
| Memoryless respondent: adaptive questioning verifies or refutes exactly what passive observation does, surely and in the limit, for arbitrary and for computable judges | `intSurelyVerifiable_iff`, `intLimitVerifiable_iff`, `intEffSurelyVerifiable_iff`, `intEffSurelyRefutable_iff`, `intEffLimitVerifiable_iff` | variant of a known result: Kelly (1996), Proposition 14.9, pp. 367–368 (experimenting and passive inquiry) |
| Theorems 1, 2, 9, 14 and Corollary 10 for the interactive judge | `int_thm1a`, `int_thm1b`, `int_thm2`, `int_thm9`, `int_cor10`, `int_cor10_singleton`, `int_thm14_iff` | corollaries of the row above |
| Respondent with memory: a judge can test about the respondent exactly what can be tested passively about the answer sequence it receives | `memory_surely_iff`, `memory_limit_iff`, `memory_effSurely_iff`, `memory_effLimit_iff` | no precedent found; elementary |
| With memory, computability of the respondent as a whole does not show even in the infinite transcript | `memory_invisible`, `memory_global` | no precedent found; elementary |
| Yes/no answers: Theorems 1(a), 2, 9 with memory; Theorem 14 with memory, for sure refutation; a judge who cannot restart the respondent can single out no respondent, not even a computable one; Theorem 2 for a judge who may restart the respondent | `memory_thm1a`, `memory_thm2`, `memory_thm9_limit`, `memory_thm9_refutable`, `memory_thm14_iff`, `memory_singleton`, `rewind_thm2` | no precedent found |

**B. The gap between topological and effective testability** (B.18; `Oracle.lean`, `OracleThm14.lean`).
The judge may use an oracle x.

| Content | Lean | Literature |
| --- | --- | --- |
| Testable by some method ⇔ effectively testable relative to some oracle | `surely_iff_exists_oracle`, `refutable_iff_exists_oracle`, `limit_iff_exists_oracle`, `isOpen_iff_exists_oracle` | known: Moschovakis (2009), Theorem 3E.4 |
| Theorem 2 holds for every oracle, and one level higher for "not computable from x" | `thm2_every_oracle`, `thm2_relativized` | relativization of Theorem 2 |
| For yes/no answers, {χ} is surely refutable (equivalently: verifiable in the limit) by an x-judge ⇔ χ ≤_T x | `singleton_refutable_iff`, `singleton_limit_iff` | known: relativized form of the isolated-member result (Cenzer 1999) |
| Theorem 9 relative to x | `thm9_rel_refutable`, `thm9_rel_limit` | relativization of Theorem 9 |
| Theorem 14 relative to x: exactly the functions hyperarithmetic in x can be certified | `thm14_rel_iff`, `hyperarithmeticIn_of_format`, `format_of_hyperarithmeticIn` | known: Moschovakis (2009), 4A.8 with 3I.2; Kihara, Marcone & Pauly (2020), Corollary 3.4 |
| Every function can be certified for a suitable judge; Corollary 15 (O) does not survive an oracle | `every_function_certifiable`, `oracle_goes_beyond`, `oracle_goes_beyond_chiO` | consequence of the row above |
| In ℕ^ℕ the equivalence with χ ≤_T x fails for computable x; the upper bound for sure refutation is "hyperarithmetic in x" | `baire_singleton`, `baire_gap`, `baire_gap_nat` | known: Moschovakis (2009), 3E.16 |

**C. Bell-type assumptions** (B.19; `Bell.lean`, `BellRandom.lean`). Separated devices answer in rounds;
a local model maps the past to a table of answers. "Unguessable" inputs: every computable guessing
rule is right at least once.

| Content | Lean | Literature |
| --- | --- | --- |
| Separated devices that win every round of a game without a perfect local table, on unguessable inputs, are not machines (deterministic conclusion) | `certifies_nonmachine`, `chsh_certifies`, `ghz_certifies` | in the spirit of Bendersky et al. (2016, 2017); this form not found |
| For games where the losing question can be chosen freely (CHSH, GHZ) the assumption on the inputs is exact: a local machine wins every round on z ⇔ z is not unguessable | `localMachine_iff`, `chsh_iff`, `ghz_iff` | the "loophole" direction is known (Bendersky et al. 2016); no precedent found for the equivalence |
| Separation is needed; what is certified is non-machine, not non-local | `nonlocal_machine_wins`, `local_nonmachine_wins` | elementary |
| With at least two questions, unguessable inputs are not computable, and the assumption is not testable even in the limit | `unguessable_not_computable`, `unguessable_not_limitVerifiable` | no precedent found |
| "Every round is won" is only refutable, never finally confirmed | `wins_refutable`, `wins_not_surelyVerifiable` | elementary |
| If every question has positive probability, independent random inputs are unguessable with probability 1; a local model fixed in advance, machine or not, loses with probability 1 | `unguessable_ae`, `certifies_ae`, `fixed_model_loses_ae` | the usual Bell argument |
| The questions of all rounds must have the same distribution: if the probability of some question decreases fast enough, the rule that always guesses it never hits with positive probability, so unguessability with probability 1 fails | `b19_never_hits`, `b19_common_law_needed` | elementary |

### Theorems 20 and 21: noisy Bell certification, and the judge who uses randomness (Sections 3.5–3.6)

Two questions that an earlier draft of the paper left open. As above, every row is machine-proved, and
"no precedent found" does not mean that the statement is new.

**D. The judge who uses randomness** (Theorem 21, B.21; `RandomJudge.lean`, `RandomInteractive.lean`). The judge tosses
coins; every verdict is an event. "Two-sided p-verification": on H the judge settles on "yes" with
probability at least p, outside H with probability at most 1 − p. "One-sided": outside H with
probability 0.

| Content | Lean | Literature |
| --- | --- | --- |
| Main step: for every random judge and threshold c, "the judge settles on yes with probability above c" is verifiable in the limit *without* randomness; for rational c also effectively | `cutpoint_limitVerifiable`, `cutpoint_eff` | the topological part is known for finite automata: Chadha, Sistla & Viswanathan (2011), Lemma 3.2; no precedent found for arbitrary and for computable judges |
| With p > 1/2 (two-sided), p > 0 (one-sided), or any probability gap, randomness adds nothing | `twoSided_iff`, `effTwoSided_iff`, `oneSided_iff`, `effOneSided_iff`, `gap_iff`, `effGap_iff` | in the spirit of Pitt (1989); no precedent found in this form |
| "Not a machine" is two-sidedly p-verifiable ⇔ p ≤ 1/2, for arbitrary and for computable judges, and for p ≤ 1/2 one coin toss verifies *every* hypothesis; one-sidedly never | `twoSided_notK_iff`, `effTwoSided_notK_iff`, `twoSided_trivial`, `oneSided_notK` | no precedent found |
| What does become possible: a computable judge settles on "yes" with probability 1 exactly on the non-machines; in general, verification with probability 1 = Π⁰₃ | `almostSure_notK`, `almostSure_iff`, `effAlmostSure_iff` | Π⁰₃ is also the class of Kelly's (1996) gradual verification; no precedent found for the judge with coin tosses |
| Theorems 9 and 14 and Corollary 10 (for {χ}: not verifiable) hold for p > 1/2; Theorem 9 fails for p ≤ 1/2 and for verification with probability 1 | `random_thm9`, `random_thm14_iff`, `random_cor10_singleton`, `thm9_fails_half`, `thm9_fails_almostSure` | corollaries of the rows above |
| Theorem 16 survives (countable answer set, measurable question rule): an interactive random judge can be replaced by a passive one with the same event "settles on yes" | `exists_passive`, `intGap_iff`, `intEffGap_iff`, `int_random_notK` | no precedent found; elementary |
| Without the assumption that verdicts are events, "settles on yes" need not be a Borel event | `settles_not_measurable` | elementary |

**E. Noisy, statistical Bell certification** (Theorem 20, B.20; `BellStat.lean`, `BellStatRandom.lean`). c(G, ν) is the
classical value, the largest expected win of a table (3/4 for CHSH and GHZ with uniform questions).
Inputs are "ν-stochastic" if every computable rule that names a *set* of questions for the next round
scores at least its expected number of hits, up to o(n).

| Content | Lean | Literature |
| --- | --- | --- |
| On ν-stochastic inputs a local model whose rate of won rounds has an upper limit above c(G, ν) is not computable; holds for every single run | `certify_stat`, `chsh_certify_stat` | in the spirit of Bendersky et al. (2016); this form not found |
| Exact condition for CHSH and GHZ with uniform questions: some computable local model exceeds 3/4 on z ⇔ z is not stochastic | `chsh_stat_iff`, `ghz_stat_iff`, `stat_iff_uniform` | no precedent found |
| The equivalence holds *only* for the uniform distribution; for every ν, in games as above, the exact condition is a single-question guessing rule whose hit rate has a lower limit below the smallest weight | `stat_iff_only_uniform`, `stat_iff_guess`, `value_critical` | no precedent found |
| Independent draws from ν are ν-stochastic with probability 1, so with probability 1 no computable model exceeds c(G, ν) | `stochastic_ae`, `certifies_stat_ae` | law of large numbers for countably many rules; standard method |
| A local model fixed in advance, machine or not, exceeds c(G, ν) by ε after n rounds with probability at most exp(−ε²n/4) | `fixed_model_tail`, `fixed_model_stat_ae` | known type of bound: Gill (2003), Bierhorst (2014) |
| The price: if no question has weight 1, stochastic inputs are not computable, and the assumption is not verifiable even in the limit | `stochastic_not_computable`, `stochastic_not_limitVerifiable` | related: Ki & Linton (1994); no precedent found in this form |
| "The rate stays above c" (lower limit, c rational) is verifiable in the limit, but for 0 ≤ c < 1 neither refutable in the limit nor surely verifiable or refutable; "every round is won" is surely refutable and therefore also verifiable in the limit | `rate_effLimitVerifiable`, `rate_not_limitRefutable`, `rate_not_surely`, `wins_refutable`, `wins_effLimitVerifiable` | elementary |

### Theorem 22: "the respondent is a machine" (Section 3.6; B.22)

Theorem 2 is about ¬K, "the respondent is not a machine". This part is about K itself and about how
the results relate to Kelly (1996); chapter numbers are those of the book (the introduction is
Chapter 1). Every row is machine-proved, and "no precedent found" does not mean that the statement
is new. Files: `MachineSide.lean`, `Gradual.lean`, `Lucas.lean`, `HighOracle.lean`.

| Content | Lean | Literature |
| --- | --- | --- |
| Some method verifies K in the limit | `K_limitVerifiable` | known: Kelly (1996), Example 3.5, pp. 55–57 |
| A computable method that settles on "yes" on every machine says "yes" on all extensions of some finite sequence; so an effectively limit-verifiable hypothesis that contains every machine contains a whole cone | `exists_cone`, `cone_of_effLimitVerifiable` | variant of a known result: effective Baire category theorem (used e.g. in Brendle et al. 2014, p. 9) |
| No computable method verifies K in the limit | `K_not_effLimitVerifiable` | known: follows from Kelly (1996), Proposition 7.12, p. 175; direct proof here |
| A judge with the power of an oracle x can verify in the limit neither that the respondent is computable from x, nor that it is not | `same_kind` | relativization of the above and of Theorem 2 |
| A computable judge with coin tosses p-verifies K only for p ≤ 1/2, and does not verify K with probability 1 either; ¬K it does verify with probability 1 | `effTwoSided_K_iff`, `K_not_effAlmostSure`, `almostSure_asymmetry` | K ∈ Σ⁰₃ ∖ Π⁰₃ is known: Kelly (1996), Proposition 7.12; the reading with coin tosses is ours |
| Gradual verification (degrees of confidence in [0, 1] that tend to 1 exactly if the hypothesis is true) = verification with probability 1 by a judge with coin tosses, for arbitrary and for computable judges | `gradual_iff_almostSure`, `effGradual_iff_almostSure` | gradual = Π⁰₃ is known: Kelly (1996), Propositions 4.22 (p. 113) and 7.9(c) (p. 170); no precedent found for the connection |
| Lucas's hypothesis with yes/no answers, {χ_TA}: effectively refutable in the limit, not effectively surely refutable, not effectively verifiable in the limit | `lucas` | known: Kelly (1996), Propositions 7.13, 7.15, 7.18, pp. 177–180 |
| A judge with oracle x verifies K in the limit ⇔ x is high (x′ ≥_T ∅″); the halting problem suffices | `K_effLimitVerifiableRel_iff`, `K_verifiable_from_halting` | no precedent found; related: Jockusch (1972), as quoted in Kjos-Hanssen, Stephan & Terwijn (2017), Theorem 13 |

### The finite core of the game

The game ["Human or machine?"](https://describability.netlify.app/?lang=en) that accompanies the paper shows finite cases of the statements on 14
nights. Its finite computations are defined in `GameDefs.lean`; `GameCore.lean` proves what they mean
and connects them to the paper (for example `coin_dTV`: the integer computation of night 4 is the
distance `dTV` of Theorem 6). `lake exe gamecore` prints the values of the same definitions, stored in
`game/game-core.json`, and CI compares the two. The theorems are checked by the kernel; the JSON file
also depends on the Lean compiler. The table of the nights is in `REPORT.md` (Round 17, in Hungarian).

### Provenance of the results

| The paper's statement | Lean theorem | Provenance |
| --- | --- | --- |
| Corollary 10, singleton case | `CantorSpace.cor10`, `CantorSpace.cor10_singleton` | Kelly & Schulte (1995), Lemma 7.B.4 |
| Proposition 13 (truth + least witnesses, Π⁰₁ singleton) | `prop13_singleton`, `prop13_refutable`, `prop13_excludes` | Kelly & Schulte (1995), Lemmas 7.C.5–7.C.6; the authors trace it back to the classical result of Hilbert and Bernays (p. 30) and follow Hinman's (1978, Theorem 4.3) exposition in the proof; here formulated for the sentences of arithmetic and Tarski's truth conditions |
| Theorem 14(b), singleton arithmetical case | `thm14b` | Kelly & Schulte (1995), Lemma 9.2 |
| Theorem 14, full characterization | `thm14_converse`, `thm14_iff` | known: Monin & Patey (2019); Kihara, Marcone & Pauly (2020), Corollary 3.3 (the member of a Π⁰₁ singleton is hyperarithmetic) |
| B.9, unbounded answers | `unbounded_counterexample` | consistent with Kelly & Schulte (1995), Theorem 5.1 (infinite observation alphabet) |
| Theorem 9 | `CantorSpace.thm9_limit`, `thm9_refutable` | a consequence of Kreisel's (1959) observation (a countable Π⁰₁ class has a computable member; Cenzer 1999); the application to non-singleton mechanism hypotheses is the paper's |
| Theorems 1–6 | see D.1 of the paper | applications of known results, or elementary |
| Theorems 16–17, interactive observation | `intSurelyVerifiable_iff` … `int_thm14_iff`, `memory_surely_iff` … `memory_thm14_iff`, `rewind_thm2` | Theorem 16: variant of Kelly (1996), Proposition 14.9; Theorem 17: according to D.1 of the paper a relative of part (c) is in Chapter 14 of Kelly (1996), for the exact statements no precedent found; the setting is that of Turing (1950), Block (1981), Kelly (1996) and Angluin (1988) |
| Proposition 18(a), topological = effective relative to an oracle | `surely_iff_exists_oracle`, `limit_iff_exists_oracle` | known: Moschovakis (2009), Theorem 3E.4 |
| Proposition 18(c), (e), oracle needed for a single behaviour | `singleton_refutable_iff`, `singleton_limit_iff`, `baire_singleton`, `baire_gap` | known: relativized isolated-member result (Cenzer 1999); Moschovakis (2009), 3E.16, 4A.8 |
| Proposition 18(d), Theorem 14 relative to an oracle | `thm14_rel_iff` | known: Moschovakis (2009), 4A.8 with 3I.2; Kihara, Marcone & Pauly (2020), Corollary 3.4 |
| Theorem 19(a), Bell-type certification | `certifies_nonmachine`, `chsh_certifies`, `ghz_certifies`, `certifies_ae` | machine-proved; related to Bendersky et al. (2016, 2017), under different assumptions |
| Theorem 19(b), exact condition on the inputs | `localMachine_iff`, `chsh_iff`, `ghz_iff` | machine-proved; one direction is the computability loophole of Bendersky et al. (2016); no precedent found for the equivalence, we do not know whether it is new |
| Theorem 21(a), (b), judge who uses randomness | `cutpoint_limitVerifiable`, `cutpoint_eff`, `twoSided_iff`, `effTwoSided_iff`, `twoSided_notK_iff` | machine-proved; for finite automata the topological part is Lemma 3.2 of Chadha, Sistla & Viswanathan (2011); related to Pitt (1989); no precedent found for the general and the effective form, we do not know whether it is new |
| Theorem 21(c), verification with probability 1 | `almostSure_iff`, `effAlmostSure_iff`, `almostSure_notK` | machine-proved; the class Π⁰₃ and K ∈ Σ⁰₃ are in Kelly (1996), Propositions 4.22, 7.9(c), 7.12; no precedent found for the judge with coin tosses, we do not know whether it is new |
| Theorem 22 (K, {χ_TA}, high oracles); gradual verification (B.21) | `MachineSide.lean`, `Gradual.lean`, `Lucas.lean`, `HighOracle.lean` | see the table under "Theorem 22" |
| Theorem 20(a), (c), statistical Bell certification | `certify_stat`, `certifies_stat_ae` | machine-proved; related to Bendersky et al. (2016); the bound for one fixed model (`fixed_model_tail`) is of a known type (Gill 2003; Bierhorst 2014) |
| Theorem 20(b), exact condition on the inputs, statistical | `chsh_stat_iff`, `ghz_stat_iff`, `stat_iff_only_uniform` | machine-proved; no precedent found, we do not know whether it is new |

Most of the mathematical results are known, or are variants of known results. The paper's own
contribution (to our knowledge): the classification of the mechanism hypotheses H1–H4
(Proposition 12), the application of Theorem 9 to non-singleton hypotheses, the notion of a
certification format, and two interpretive conclusions: the testability dilemma, and that the
result of reflection can be certified while its source (recognizing Kleene's O) cannot. This
repository is a machine verification of all numbered statements, not a collection of new
mathematical theorems.

### Example: what a stated theorem looks like

```lean
/-- In the paper: Theorem 9, second statement. -/
theorem thm9_refutable {H : Set Cantor} (hH : EffSurelyRefutable H) (hne : H.Nonempty)
    (hK : ExcludesMachines H) : Cardinal.mk H = Cardinal.continuum

/-- In the paper: Theorem 14(b), first statement. -/
theorem thm14b {α : Type*} [Primcodable α] {f : ℕ → ℕ} (hf : ¬ Hyperarithmetic f) :
    ¬ ∃ (Φ : List α → ℕ → Option ℕ) (H : Set (ℕ → α)), CertFormat f Φ H ∧ Sigma11Cl H
```

Above every theorem a comment states which statement of the paper it corresponds to and how the
formalization differs from it. Above the auxiliary lemmas there is a one-line "Auxiliary lemma …"
comment.

---

## 3. How

### The basic notions in Lean

- **Behaviour.** `Cantor := ℕ → Bool`, with certificates `ℕ → α` (`α` an encodable type).
- **Initial segment.** `pref ω n`, `prefN y n`, a finite list.
- **Method.** `M : List Bool → Bool`. In the effective notions `Computable M`, in the sense of
  Mathlib's computability theory (partial recursive functions).
- **K.** `{ω | Computable ω}`.
- **Π⁰₁-class.** `{ω | ∀ n, B (ω↾n) = true}`, where B is computable.
- **Law.** A probability measure on Cantor space. The fair coin is the infinite product of
  Bernoulli(1/2) (`coin half`).
- **Turing functional.** A computable `Φ : List α → ℕ → Option ℕ`. Φ^y(n) is the value obtained
  on the first initial segment on which Φ is defined (`Outputs`).
- **Certification format.** `CertFormat f Φ H`: Φ is computable, H is nonempty, and Φ^y = f for
  every y ∈ H.

### The harder parts

Mathlib has no arithmetization, no PA, and no hyperarithmetic theory. The project builds these
up to the extent needed.

- **Gödel numbering** (`Godel.lean`). A bijective coding of the language of arithmetic
  (`Formula ≃ ℕ`). Substitution, closedness and atomic truth are primitive recursive.
- **Arithmetization** (`Arith.lean`, `Sigma1.lean`, `Lemma11.lean`).
  - With Gödel's β-function the graph of every primitive recursive function is definable, also
    in Σ₁ form (∃w δ, δ a bounded formula).
  - From this, halting can be expressed by a Π₁/Σ₁-sentence. This proves that χ_TA is not
    computable, and Lemma 11, first for a concrete, then for an arbitrary computable
    Π₁-enumeration (`Enumerations.lean`).
  - Tarski's undefinability theorem, by representing the diagonal function
    (`Undefinability.lean`).
- **Reindexing** (`Reindexing.lean`). A computable reindexing transfers initial segments between
  the paper's representation with the σ-enumeration and pairs coded as numbers and the
  representation by formula codes; refuting methods and Turing functionals transfer this way as
  well.
- **Peano arithmetic** (`PA1–PA3.lean`).
  - One-sided sequent calculus with primitive recursive proof checking.
  - Soundness (`prov_sound`), Δ₀- and Σ₁-completeness.
  - On this rests the Rosser sentence, and with it the "excludes all machines" cell of row H4.
- **Theorem 4(b)** (`Thm4bc.lean`). Sacks's majority-vote proof.
  - Density lemma from the outer regularity of the measure: a set of positive measure has a
    cylinder in which its relative measure is > 1/2.
  - x(n) is then computable by search.
- **Theorem 14(b)** (`Hyp1.lean`). An early draft of the paper used Kreisel's basis
  theorem; the published version uses the same direct Σ¹₁ argument as the formalization
  (`hyperarithmetic_of_format`), together with the Suslin–Kleene theorem. Since Φ^y = f for every y ∈ H, both the graph of f and its complement are directly Σ¹₁, so f
  is hyperarithmetic (Δ¹₁).
- **Theorem 14(a) and the full characterization** (`Thm14Converse.lean`). The graph of f is Σ¹₁:
  f(n) = m ⇔ ∃z ∀k B((n, m), z↾k). A behaviour carries a value for every n together with a
  witness z; H = "every value has a valid witness" is a Π⁰₁ class, nonempty (true values with
  their witnesses), and each of its elements carries exactly f.
- **Corollary 15** (`Hyp2.lean`, `Hyp3.lean`). The paper cites Sacks (1990) for the
  Π¹₁-completeness of W and O, from which it follows that neither is Σ¹₁. Here both are proved.
  - Universal Σ¹₁ set → diagonal set → computable reduction.
  - For W via the Kleene–Brouwer ordering of trees.
  - For O via the recursion theorem: for every tree node we build a notation 3·5^h that is in O
    exactly when the subtree below the node is well-founded.

### Where the formal proof takes a different route

The statements are the same; only some proofs replace a cited theorem by a direct argument.

| The paper's citation | In the formalization |
| --- | --- |
| Tarski: truth is not definable, hence χ_TA is not computable (early draft) | reduction to the halting problem; the published version (B.13) does the same (undefinability is also proved separately) |
| Π⁰₂-completeness of Tot (H2, 4th column) | direct diagonalization with the recursion theorem |
| Gödel–Rosser (H4) | a direct form of the Rosser argument |
| de Leeuw–Moore–Shannon–Shapiro / Sacks (4(b)) | Sacks's proof |
| Kreisel's basis theorem (14(b), early draft) | the published version (B.14) uses the same direct Σ¹₁ argument as the formalization (`hyperarithmetic_of_format`), together with the Suslin–Kleene theorem |
| Sacks: W and O are Π¹₁-complete (15) | full proof (`pi11_complete_W`, `pi11_complete_O`) |

---

## 4. Deviations from the text of the paper

These are modelling decisions; the report justifies each of them.

- **Σ¹₁ and hyperarithmetic.** Σ¹₁ is defined by Kleene's normal form (∃z ∈ ℕ^ℕ ∀k, a
  computable condition on z↾k), and a hyperarithmetic function is one whose graph is Δ¹₁. Their
  equivalence with the textbook form is proved: Kleene's normal form theorem
  (`NormalForm2.lean`) and the Suslin–Kleene theorem with the constructed hyperarithmetic
  hierarchy (`Hyperarithmetic5.lean`).
- **Kolmogorov complexity.** Proved with three measures: the code number of the program, the
  bit length of the code, and program length on an arbitrary additively optimal machine
  (`ChaitinOptimal.lean`). The last one is the usual notion; for the first two we do not claim that
  they agree with it up to a constant. The formal system is modelled abstractly: a sound, computable
  enumeration of the theorems "KC(x) > m".
- **Π₁-sentences.** Of the form ∀x δ (δ bounded). Quantifier blocks can be contracted to this
  form (`pi1_block`), and the results hold for an arbitrary computable enumeration
  (`Enumerations.lean`).
- **KK_f.** Represented by a single non-computable sequence, as the paper's proof of 4(c) also
  does.
- **PA.** One-sided sequent calculus; equivalent to textbook Hilbert-style PA
  (`PAEquiv.pa_equivalence`). The results need only soundness and Σ₁-completeness.
- **Indexing.** In the main files H4 and H5 are indexed by formula codes (for a non-sentence code
  the answer is fixed); the transfer to the paper's representation with the σ-enumeration and
  pairs coded as numbers is proved (`Reindexing.lean`).
- **Turing functional.** A use-principle, initial-segment definition (Mathlib's
  `RecursiveIn` is not used). Computability: Mathlib's `Computable` notion, on the basis of the
  Church–Turing thesis.
- **Interactive judge.** A questioning rule `q : List (ℕ × α) → ℕ` and a verdict `M` on
  transcripts. For a respondent with memory "machine" can mean the respondent as a whole or the
  answers it gives to this judge; both readings are treated (`memory_global`, `memory_thm2`).
- **Oracle.** g ≤_T x is defined by a use-principle normal form (`RecFn`); for functions ℕ → ℕ it is by
  definition the notion used for the hyperarithmetic hierarchy (`recFn_iff_recIn`). "Hyperarithmetic in x" is defined as Δ¹₁(x).
- **Bell-type assumptions.** Separation, unguessable inputs and winning every round are explicit
  hypotheses of the theorems, not axioms.
- **Judge who uses randomness.** A map from coin sequences to judges whose verdicts are events
  (`MeasurableJudge`); in the effective version one program computes the verdict from the transcript
  and the coin sequence. "Verified with probability 1" sets no bound on the error outside H.
- **Stochastic inputs.** The error is divided by the number of *all* rounds, not of the selected ones
  as in Church (1940). Only this affects a rate of won rounds, and the characterization is proved
  for it. How the two notions compare is not formalized.
- **Program indices.** Those of Mathlib's `Code` coding (W, O, in Corollary 15); the statements
  refer to this numbering.

## 5. What is not formalized

Apart from the items below, every mathematical statement of the documentation is machine-proved, including the equivalence of
the definitional choices with the textbook form (without an oracle). Not formalized:

- **The remark on models of ZFC next to Theorem 5** (Hamkins–Linetsky–Reitz). The paper only
  cites it as well; formalizing it would require model theory of ZFC, which Mathlib does not
  have.
- **Oracle Turing machines (and Mathlib's `RecursiveIn`) ↔ use-principle functional, `Code` ↔ Turing
  machine.** A standard
  choice of model; A.1 of the paper also appeals to the Church–Turing thesis.
- **The relativized Suslin–Kleene theorem.** "Hyperarithmetic in x" is used in its Δ¹₁(x) form; the
  equivalence with the hierarchy built over x is proved only without an oracle
  (`Hyper.suslin_kleene`).
- **Quantum mechanics.** That entangled devices win the GHZ game in every round, and CHSH not, is
  cited from the literature (Mermin 1990; Brassard, Broadbent & Tapp 2005).
- **The quantum value of CHSH.** That entangled devices reach the rate cos²(π/8) ≈ 0.854, and no more,
  is cited (Tsirelson 1980; Cleve, Høyer, Toner & Watrous 2004). The statistical theorems only need a
  rate above 3/4.
- **Two side remarks of the paper.** That the best test tells two laws apart with probability at most
  (1 + d_TV)/2 (example in B.6), and the form of Theorem 2 for answers with witnesses (Table 9, row
  "checkable witnesses"). The first is a standard fact, the second follows from `thm2`.
- **Respondents with memory facing a random judge.** `RandomInteractive.lean` treats the memoryless
  respondent.

---

## 6. Reliability

**Rules the project follows:**
- no `sorry` and no custom axiom;
- every theorem is followed by `#print axioms`, and only the axioms `propext`, `Classical.choice`
  and `Quot.sound` occur;
- above every theorem a comment states its counterpart in the paper and the deviation;
- no statement is weakened silently.

**Machine verification** (`verification/verify.sh`, a single command, about 5 minutes):

| Step | Result |
| --- | --- |
| Clean rebuild | no errors |
| Theorems / `#print axioms` / outputs | 1508 / 1508 / 1508, matching per file as well |
| Forbidden keywords (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, …) | none |
| Axiom audit on all 4911 `Describability.*` declarations of the compiled environment (including definitions and generated auxiliary theorems) | only the three allowed ones |
| Kernel replay (`leanchecker`), all 63 modules | no errors |
| Independent external kernel (`nanoda`, Rust): the full dependency closure, 41 869 declarations | no errors |
| Independent specification (`spec-check.sh`): Comparator with `nanoda` on its 16 statements | accepted |
| The same: deliberately wrong variants of these statements | all 25 rejected by Comparator, and all 25 proved false |
| The same: vacuity check of its 41 definitions and 16 statements | no findings |
| The same for part two (`Challenge2`, `2b`, `2c`, `3`, `3b`, `4`, `4b`, `5a`, `6a`): 83 statements | accepted; all 100 wrong variants rejected and proved false |
| Statements of part two without a solution | 5, all empty (proved): Corollary 15 for W and O, 18(d) for O, both sentences of 22(d). Two more (`spec_3`, `spec_3_data`) were left out, because they are empty and a definition they use does not compile |
| The new versions of these seven, in `Challenge6.lean` and `Challenge6b.lean` | proved on copies of the definitions (`Solution6.lean`, `Solution6b.lean`), 12 wrong variants rejected and proved false. `Challenge6.lean` does not compile as received, so Comparator was not run on the two files, and the statements are not counted as accepted |

**Content review.** Machine verification guarantees the correctness of the proofs, not that the
Lean statement says what the paper says. Three independent reviews compared this against the text
of the paper. None found a statement weaker than or different from the paper's, a contradictory
hypothesis, or a trivially true conclusion. The gaps found (five unnumbered statements, outdated
comments) were filled. In Round 9 the claims of the documentation that had no proof (e.g. "only a
renaming", "can be contracted to one quantifier", "Π¹₁-complete") were either proved or
reworded. Sample instances confirm that the definitions are nonempty: for example W ≠ ∅, 2 ∈ O,
H4 ≠ ∅, and the hypotheses of Theorem 9 can be satisfied together. These reviews predate
Theorem 14(a) in its present form, Theorems 16–21 and the results about K. The noisy Bell certification,
the judge who uses randomness and the results about K were reviewed in Round 15 by three separate AI
sessions: each translated the Lean statements, without comments, back into ordinary mathematics, and only
then compared them with the documentation. They found no false or vacuous theorem, but two theorems that
said less than their comments (stronger versions are now in `OracleSupplement.lean`) and several
missing hypotheses in this README (corrected).

In Round 16 all numbered statements were compared with the text of an earlier, unpublished draft of the
paper. One difference of substance was found: Theorem 3 was proved for another measure of program length
than the paper's (it is now proved for the usual one as well). Eight conditions were missing from the
draft (listed under "Hypotheses that the formalization brought to light"), and what had no theorem of its
own is now in `PaperSupplement.lean` and `ChaitinOptimal.lean`.

In Round 19 the published version 1.0 was compared with the Lean statements: Sections B.1–B.22 and
C.1–C.3 of the English text, by the AI that wrote the formalization and by a separate AI session that did
not know its findings; a third AI session compared the Hungarian text with the English one. No
difference of substance was found in the lettered parts of the numbered statements. The probabilistic
version added to Theorem 19 in B.19 lacks a condition: the questions must be drawn from the same
distribution in every round. This and the imprecise sentences found, mostly in remarks and summaries,
are listed in `REPORT.md` (Round 19, in Hungarian). All 155 theorem names in C.1 and C.3 were checked with the compiler under their full
names.

**Which model did what.**

| Work | Tool and model | Source |
| --- | --- | --- |
| text of the paper, task descriptions | Claude, Claude Opus 5.6 | the author |
| Lean code | Claude Code, automatic model choice: Claude Opus 5.5 on 22 December 2026, Claude Opus 5.6 from 27 to 30 December 2026 | session log |
| search for prior work | Gemini Deep Research, model Gemini Helium, high thinking level | the author |
| independent specification, version 2 (`Challenge.lean`, `ambiguities.md`) | GPT-6, without a Lean compiler and without knowledge of this repository | `ambiguities.md` and the author |
| the two technical additions that make version 2 compile | Claude Code, Claude Opus 5.6 | session log |
| bridges, solution, negative tests, comparison | Claude Code, Claude Opus 5.6 | session log |
| back-translation of the specification into English (`review.json`) | a separate session of Claude Opus 5.6 that saw only the Lean text | session log |
| plain-language description of the specification, for the author's comparison (`author-check.hu.md`) | Claude, Claude Opus 5.6 | `author-check.hu.md` |
| rejected version 3 of the specification (`history/`) | Gemini 3.1 Pro in Google Colab, with a Lean compiler | the author |

**Independent specification.** GPT-6 wrote a Lean specification of nine statements of the paper (Theorems 2, 9,
14, 19(a), 19(b), 21(a), 22(a), 22(b) and Corollary 10), in 16 Lean statements, from the text of the paper's
appendices and without seeing this repository. It had no compiler, so Claude Code added one `open` line and one
type class instance; no definition and no statement was changed. `Bridge.lean` proves that the definitions of the
specification are equivalent to those of the repository, `Solution.lean` derives the 16 statements from the
theorems of the repository, and Lean Comparator accepts the result with the Lean kernel and `nanoda`. In one
place the two models differ: a GHZ device sees only its own earlier questions in the specification, and all
earlier questions in the repository; the theorem of the repository is the more general one
(`verification/differences.md`, in Hungarian). An earlier version of the specification failed because its
definitions were empty, and the check caught it.

This certifies that the repository proves what the specification says. It does not certify that the
specification says the same as the paper. On 30 December 2026 the author compared the paper item by item with a
plain-language description of the specification, and judged all nine statements to agree
(`verification/author-check.hu.md`, in Hungarian). The author did not check the Lean code and is not an independent
reviewer.

**Part two.** A second set of files, also by GPT-6, covers the other numbered statements: 81 requested statements
in eight files, and later files for the gaps. After technical repairs by Claude Code, listed line by line in `REPORT.md`,
the eight files compile. Two repairs went beyond notation and were made with the author's permission: the answer type of one
definition is now general, and the part on Theorem 3 is left out. 73 of the 81 statements are proved and accepted by
Comparator. One was false, because it read Theorem 21(d) too broadly; it has been replaced by three accepted statements
(`Challenge5a.lean`). The other seven are empty: they speak about a universal machine or an enumeration that cannot exist as
defined there. New versions of these seven are in `Challenge6.lean` and `Challenge6b.lean`. Their statements are true, and
are proved here (`Solution6.lean`, `Solution6b.lean`) on copies of the definitions, but `Challenge6.lean` does not compile as
received: in one definition five terms are broken over lines in a way that Lean does not read, and one notation is outdated.
Until the file is corrected, Comparator cannot check these seven, and they do not count as accepted. They concern Theorem 3,
Corollary 15, the part of Proposition 18(d) on Kleene's O, and Theorem 22(d). Three more statements of `Challenge6b.lean`, on
18(c) and 21(e), do not need the faulty file; they are accepted (`Challenge6a.lean`). Of the 22 numbered statements of
the paper, 18 are fully covered by accepted specified statements, two in part (Theorems 19 and 22), and two not at all
(Theorem 3, Corollary 15). The author has not compared part two with the paper. Details:
`verification/differences.md`, section 6 (in Hungarian).

All the other reviews and comparisons were done by AI. No human has checked the proofs. For nine statements the
author, too, has compared the Lean statements with the paper, on the basis of a plain-language description.

---

## 7. Building and verification

Requirement: [elan](https://github.com/leanprover/elan). The `lean-toolchain` file pins Lean
4.37.1, and `lakefile.toml` pins Mathlib `v4.37.1`.

```bash
git clone https://github.com/robertlakatos/describability.git
cd describability
lake exe cache get          # precompiled Mathlib (instead of building from source)
lake build                  # build the project, with the #print axioms outputs
./verification/verify.sh   # the full machine verification (7 steps)
./verification/spec-check.sh   # only the independent specification (step 7, about 5 minutes)
```

Checking a single file on its own: `lake env lean Describability/Hyp1.lean`.

## 8. File structure

```
describability/
├── Describability.lean          the root module (imports every file)
├── Describability/
│   ├── Tarski.lean           syntax, truth, H5, uniqueness of y* (core of Proposition 13)
│   ├── Cantor.lean           Cantor space, sure verifiability, topological core of 1(a), Theorems 2 and 9
│   ├── Thm2.lean             K; Theorem 1(a)(b), Theorem 2, first statement of 4(c)
│   ├── Lemma8.lean           Lemma 8
│   ├── Thm9.lean             Lemma 7, Theorem 9, Corollary 10
│   ├── Sanity.lean           nonemptiness checks
│   ├── Coin.lean             coin laws; 4(a), Theorem 5
│   ├── Chaitin.lean          Kolmogorov complexity (code number and bit length); Theorem 3
│   ├── FiniteRes.lean        total variation distance, computable law; Theorem 6
│   ├── Thm4bc.lean           machine using randomness; 4(b), 4(c)
│   ├── Godel.lean            Gödel numbering, primitive recursive syntactic operations
│   ├── Arith.lean            arithmetization (β-function); χ_TA is not computable
│   ├── Sigma1.lean           Δ₀-formulas, Σ₁-representability
│   ├── Lemma11.lean          Π₁-enumeration; Lemma 11; H1, H3 without hypotheses
│   ├── Prop12.lean           Proposition 12, H1 and H3 (for general R)
│   ├── Prop12H2.lean         Proposition 12, H2
│   ├── PA1.lean, PA2.lean, PA3.lean   Peano arithmetic: substitution, derivation, soundness, completeness
│   ├── Prop12H4.lean         Rosser sentence; Proposition 12, H4
│   ├── Prop13.lean           Proposition 13, certification format, Theorem 14 for arithmetical f
│   ├── Hyp1.lean             Σ¹₁, Δ¹₁, hyperarithmetic; 14(b)
│   ├── Thm14Converse.lean    14(a) and the characterization: hyperarithmetic ⇔ eff. surely refutable format
│   ├── Interactive.lean      B.16–B.17: interactive judge, respondents without and with memory
│   ├── Oracle.lean           B.18: judges with an oracle; Theorems 2 and 9, {χ} relative to x
│   ├── OracleThm14.lean      B.18: Theorem 14 relative to x; Baire space
│   ├── Bell.lean             B.19: Bell-type assumptions, CHSH, GHZ
│   ├── BellRandom.lean       B.19: random inputs
│   ├── RandomJudge.lean      B.21: the judge who uses randomness
│   ├── RandomInteractive.lean   B.21: the same with adaptive questions
│   ├── BellStat.lean         B.20: statistical Bell certification, exact condition
│   ├── BellStatRandom.lean   B.20: the same with random inputs; limits of the exactness
│   ├── RelTools.lean        tools for computability relative to an oracle
│   ├── MachineSide.lean      B.22: the hypothesis K, "the respondent is a machine"
│   ├── Gradual.lean          B.21: gradual verification = verification with probability 1
│   ├── Lucas.lean            B.22: {χ_TA} with yes/no answers
│   ├── HighOracle.lean       B.22: which oracles verify K in the limit: the high ones
│   ├── OracleSupplement.lean   Kleene's O and ℕ^ℕ versions of two oracle theorems
│   ├── PaperSupplement.lean   parts of the paper's sentences that had no theorem of their own
│   ├── ChaitinOptimal.lean   Theorem 3 for every additively optimal machine
│   ├── GameDefs.lean, GameCore.lean   finite core of the game: definitions and theorems
│   ├── Hyp2.lean             universal Σ¹₁ set, Kleene–Brouwer, W; Corollary 15 (W)
│   ├── Hyp3.lean             Kleene's O; Corollary 15 (O); W, O Π¹₁-hard
│   ├── Pi11Complete.lean    W, O in Π¹₁, hence Π¹₁-complete
│   ├── Remarks.lean     the paper's unnumbered statements
│   ├── Background.lean           background claims of A.3, A.5, B.13 (open sets, trees, ℕ^ℕ)
│   ├── Undefinability.lean   Tarski's undefinability theorem
│   ├── FiniteAlphabet.lean       Lemma 8 and Theorem 9 for a finite alphabet
│   ├── Enumerations.lean       Lemma 11, Proposition 12 H1–H3 for an arbitrary Π₁-enumeration
│   ├── Reindexing.lean      H4, H5 and formats from H5 in the paper's σ-enumeration representation
│   ├── NormalForm1.lean, NormalForm2.lean   Kleene's normal form theorem (second-order arithmetic)
│   ├── Hyperarithmetic1–5.lean   hyperarithmetic hierarchy, boundedness theorem, Suslin–Kleene
│   └── PAEquiv1–5.lean         equivalence of the PA calculus with textbook Hilbert-style PA
├── verification/
│   ├── verify.sh          the full machine verification
│   ├── game-core.sh       compares game/game-core.json with the program's output
│   ├── AxiomAudit.lean       axiom audit for every declaration
│   ├── Names.lean            name list for the independent kernel's export
│   ├── spec-check.sh      the check of the independent specification
│   ├── Challenge.lean, ambiguities.md   independently written specification (contains `sorry` on purpose)
│   ├── blind-spec-input.md   the text the specification was written from
│   ├── Challenge2.lean, 2b, 2c, 3, 3b, 4, 4b, 4c, ambiguities2.md, blind-spec-input-2.md
│   │                         part two of the specification
│   ├── Challenge5a.lean, Challenge6a.lean   six later statements, taken word for word out of files that do not compile
│   ├── Challenge6.lean, Challenge6b.lean    the newest versions of the missing statements; `Challenge6.lean` does not compile, so neither is built
│   ├── Bridge6*.lean, Solution6.lean, Solution6b.lean, NonVacuity6*.lean, negative6*/   the proofs of their statements, on copies of the definitions
│   ├── extract-check.py      are the extracted and the copied texts word for word those of the received files?
│   ├── fordito-uzenetek.md, -2, -3, -4, -5   the compiler's messages on the versions of part two and on the later files
│   ├── blind-spec-feedback-2.md   the first feedback to the writer of the specification, with the clarified sentences of the paper
│   ├── blind-spec-feedback-3b.md  the feedback on `Challenge2.lean`, with one more clarified sentence
│   ├── blind-spec-feedback-4.md   the feedback before the later files, with the final wording of six passages
│   ├── Refuted2.lean, Refuted3.lean, Empty4c.lean   the false and the empty statements of part two; the proofs
│   ├── Bridge2*.lean, Bridge3*.lean, Bridge4*.lean, PrivateNames.lean   bridges for the definitions of part two
│   ├── SolutionX.lean, comparatorX.json, NonVacuityX.lean, SpecLintX.lean, negativeX/   for `ChallengeX.lean` (X = 2, 2b, 2c, 3, 3b, 4, 4b, 5a, 6a), the same as below for part one
│   ├── PaperA8.lean          the definitions of Appendix A.8 of the paper and of the repository are equivalent
│   ├── PaperB.lean           sentences of Theorems 21 and 22 that the library has only in parts or not at all
│   ├── Bridge.lean           the definitions of the specification and of the repository are equivalent
│   ├── Solution.lean, comparator.json   the specified statements proved; the settings of Comparator
│   ├── NonVacuity.lean, HypothesesSatisfiable.lean   examples: no notion is empty, no hypotheses contradict
│   ├── SpecLintCore.lean, SpecLint.lean, lint-control.lean   automatic vacuity check, with a control file
│   ├── negative/, NegativeLemmas.lean   25 deliberately wrong variants, each proved false
│   ├── differences.md        specification, repository and paper compared (in Hungarian)
│   ├── author-check.hu.md    the author's comparison of the paper with the specification (in Hungarian)
│   ├── review.json           every specified statement with its definitions and a back-translation
│   └── history/              retired files: version 3 of the specification, `Challenge5.lean`, a false statement; not checked any more
├── .github/workflows/        CI: build and full machine verification on every push
├── game/game-core.json     the finite data of the game, printed by `lake exe gamecore`
├── GameCoreMain.lean         the printing program
├── assets/                   cover images of the game for the two READMEs
├── CITATION.cff              how to cite the paper
├── LICENSE                   Apache License 2.0
├── lakefile.toml
└── lean-toolchain
```

## How to cite

Lakatos, R. (2026). *Shadows and Objects: Observational Limits on Producibility by Turing Machines* (version 1.0). Preprint, Zenodo. https://doi.org/10.5281/zenodo.25763883

The record contains the paper in Hungarian and English, the LaTeX sources, and a shared work log of who contributed what. The preprint has not been peer reviewed.

## Licence

Copyright 2026 Róbert Lakatos. The code is licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); the text taken from the paper (`verification/blind-spec-input.md`, `verification/blind-spec-input-2.md`, `verification/blind-spec-feedback-2.md`, `verification/author-check.hu.md` and the quoted sentences) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## References

- Kelly, K. T., Schulte, O. (1995). The computable testability of theories making uncomputable
  predictions. *Erkenntnis* 43, 29–66. DOI: 10.1007/BF01131839.
- Kihara, T., Marcone, A., Pauly, A. (2020). Searching for an analogue of ATR₀ in the Weihrauch
  lattice. *Journal of Symbolic Logic* 85, 1006–1043.
- Monin, B., Patey, L. (2019). Π⁰₁-encodability and omniscient reductions. *Notre Dame Journal of
  Formal Logic* 60(1), 1–12.
- Cenzer, D. (1999). Π⁰₁ classes in computability theory. In: Griffor (ed.), *Handbook of
  Computability Theory*, North-Holland, 37–85.
- Hinman, P. G. (1978). *Recursion-Theoretic Hierarchies*. Perspectives in Mathematical Logic.
  Springer.
- Kreisel, G. (1959). Analysis of the Cantor–Bendixson theorem by means of the analytic
  hierarchy. *Bulletin de l'Académie Polonaise des Sciences, Série des sciences mathématiques,
  astronomiques et physiques* 7, 621–626.
- Angluin, D. (1988). Queries and concept learning. *Machine Learning* 2(4), 319–342.
- Bendersky, A., de la Torre, G., Senno, G., Figueira, S., Acín, A. (2016). Algorithmic
  pseudorandomness in quantum setups. *Physical Review Letters* 116, 230402.
- Bendersky, A., Senno, G., de la Torre, G., Figueira, S., Acín, A. (2017). Nonsignaling
  deterministic models for nonlocal correlations have to be uncomputable. *Physical Review
  Letters* 118, 130401.
- Block, N. (1981). Psychologism and behaviorism. *Philosophical Review* 90, 5–43.
- Brassard, G., Broadbent, A., Tapp, A. (2005). Quantum pseudo-telepathy. *Foundations of Physics*
  35, 1877–1907.
- Kelly, K. T. (1996). *The Logic of Reliable Inquiry*. Oxford University Press. DOI:
  10.1093/oso/9780195091953.001.0001.
- Mermin, N. D. (1990). Quantum mysteries revisited. *American Journal of Physics* 58, 731–734.
- Moschovakis, Y. N. (2009). *Descriptive Set Theory*, 2nd ed. American Mathematical Society.
- Brendle, J., Brooke-Taylor, A., Ng, K. M., Nies, A. (2014). An analogy between cardinal
  characteristics and highness properties of oracles. arXiv:1404.2839.
- Jockusch, C. G. (1972). Degrees in which the recursive sets are uniformly recursive. *Canadian
  Journal of Mathematics* 24(6), 1092–1099. DOI: 10.4153/CJM-1972-113-9. (Cited through the next
  item.)
- Kjos-Hanssen, B., Stephan, F., Terwijn, S. A. (2017). Covering the recursive sets.
  arXiv:1712.05875.
- Bierhorst, P. (2014). A rigorous analysis of the Clauser–Horne–Shimony–Holt inequality experiment
  when trials need not be independent. *Foundations of Physics* 44, 736–761.
- Chadha, R., Sistla, A. P., Viswanathan, M. (2011). Power of randomization in automata on infinite
  strings. *Logical Methods in Computer Science* 7(3:22).
- Church, A. (1940). On the concept of a random sequence. *Bulletin of the American Mathematical
  Society* 46, 130–135.
- Cirel'son (Tsirelson), B. S. (1980). Quantum generalizations of Bell's inequality. *Letters in
  Mathematical Physics* 4, 93–100.
- Cleve, R., Høyer, P., Toner, B., Watrous, J. (2004). Consequences and limits of nonlocal
  strategies. *Proceedings of the 19th IEEE Conference on Computational Complexity*, 236–249.
- Gill, R. D. (2003). Time, finite statistics, and Bell's fifth position. In: *Foundations of
  Probability and Physics – 2*, Växjö University Press, 179–206.
- Ki, H., Linton, T. (1994). Normal numbers and subsets of ℕ with given densities. *Fundamenta
  Mathematicae* 144, 163–179.
- Pitt, L. (1989). Probabilistic inductive inference. *Journal of the ACM* 36(2), 383–433.
  DOI: 10.1145/62044.62053.
- Turing, A. M. (1950). Computing machinery and intelligence. *Mind* 59, 433–460.
