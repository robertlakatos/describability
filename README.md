# Shadows and Objects: Observational Limits of Turing-Machine Generability, machine-checked

*English · [Magyar változat](README.hu.md)*

[![Lean Action CI](https://github.com/robertlakatos/describability/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/robertlakatos/describability/actions/workflows/lean_action_ci.yml)

This project checks the results of the paper „Árnyékok és tárgyak: a Turing-géppel való
előállíthatóság megfigyelési határai” ("Shadows and Objects: Observational Limits of
Turing-Machine Generability") in the [Lean 4](https://lean-lang.org/) theorem prover, building on the
[Mathlib](https://github.com/leanprover-community/mathlib4) library. Every numbered theorem,
lemma, proposition and corollary of the paper is formalized, without assumed hypotheses and
without `sorry`, and so are the unnumbered statements and background claims that come with a
proof. Besides the Lean kernel, two independent checkers accept the proofs. The equivalence of
the definitional choices with the textbook form is also proved (Kleene's normal form theorem, the
Suslin–Kleene theorem, the equivalence of the PA calculus with textbook PA). What is not
formalized (one literature reference of the paper and the choice of machine model) is listed in
Section 5. The repository name (`describability`) is historical: it comes from an earlier title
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
  paper studies two classes: arbitrary methods (Section 3) and computable methods (Section 4).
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
     capability can be certified by a surely refutable hypothesis (Proposition 13, 14(a)).
   - A non-hyperarithmetic capability, however, cannot be certified this way in any format
     (14(b), Corollary 15).
   - Conversely, every hyperarithmetic capability can be certified by an effectively surely
     refutable hypothesis (Theorem 14, full characterization; a known result, see "Provenance
     of the results"). So the boundary is exactly the hyperarithmetic functions.

---

## 2. What we proved

The table below maps every numbered result of the paper to its Lean theorem. The theorem names
are in the `Describability` namespace; the Cantor space part is in the
`Describability.CantorSpace` namespace.

### Section 3: negative results

| In the paper | Content | Lean | File |
| --- | --- | --- | --- |
| Theorem 1(a) | Every nonempty, surely verifiable hypothesis has a computable element | `thm1a_computable` | `Thm2.lean` |
| Theorem 1(b) | K is neither surely verifiable nor surely refutable (with arbitrary methods) | `thm1b` | `Thm2.lean` |
| Theorem 2 | ¬K (non-computable) is not verifiable even in the limit | `thm2` | `Thm2.lean` |
| Theorem 3 | Chaitin: there is c_F above which F proves KC(x) > c_F for no x | `thm3`, `thm3_data`; with bit length: `thm3_bits`, `thm3_bits_data` | `Chaitin.lean` |
| Theorem 4(a) | The fair coin yields a non-computable sequence with probability 1 | `thm4a`, `thm4a_ae` | `Coin.lean` |
| Theorem 4(b) | Whatever a machine using randomness produces with positive probability is computable | `thm4b` | `Thm4bc.lean` |
| Theorem 4(c) | For non-computable f, KK_f is not surely verifiable, and a machine using randomness realizes it with probability 0 | `thm4c` | `Thm4bc.lean` |
| Theorem 5 | With countably many exceptions, no coin law of bias p can be described in a fixed formal language | `thm5` | `Coin.lean` |
| Theorem 6 | For every law, n and ε > 0 there is a computable law whose first n observations are within total variation distance at most ε | `thm6`, `thm6_event` | `FiniteRes.lean` |

### Section 4: computable testers

| In the paper | Content | Lean | File |
| --- | --- | --- | --- |
| Lemma 7(a), (b) | An eff. verifiable in the limit H is a union of Π⁰₁-classes; an eff. surely refutable H is itself a Π⁰₁-class | `lemma7a`, `lemma7b` | `Thm9.lean` |
| Lemma 8 | An isolated point of a computable Π⁰₁-class is computable | `lemma8`; for a finite alphabet `Alphabet.lemma8_fin` | `Lemma8.lean`, `FiniteAlphabet.lean` |
| Theorem 9 | A nonempty H that excludes machines and is eff. verifiable in the limit or surely refutable has the cardinality of the continuum | `thm9_limit`, `thm9_refutable`; for a finite alphabet `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `Thm9.lean`, `FiniteAlphabet.lean` |
| Corollary 10 | An H of cardinality less than the continuum that excludes machines is neither effectively verifiable nor effectively refutable | `cor10`, `cor10_singleton` | `Thm9.lean` |
| Lemma 11 | The set T of true Π₁-sentences is not decidable; the false ones are enumerable | `lemma11a`, `lemma11b`; for an arbitrary enumeration `Pi1Enum.lemma11a`, `Pi1Enum.lemma11b` | `Lemma11.lean`, `Enumerations.lean` |
| Proposition 12, H1 | Π₁-soundness | `prop12_H1_arith`, `Pi1Enum.prop12_H1` | `Prop12.lean`, `Lemma11.lean`, `Enumerations.lean` |
| Proposition 12, H2 | Π₁-completeness | `prop12_H2_arith`, `Pi1Enum.prop12_H2` | `Prop12H2.lean`, `Enumerations.lean` |
| Proposition 12, H3 | Π₁-truth, H3 = {χ_T} | `prop12_H3_arith`, `Pi1Enum.prop12_H3` | `Prop12.lean`, `Lemma11.lean`, `Enumerations.lean` |
| Proposition 12, H4 | Complete, consistent extensions of PA | `prop12_H4`; with the σ-enumeration `SentEnum.prop12_H4P` | `Prop12H4.lean`, `Reindexing.lean` |

The `Pi1Enum.*` theorems are about an *arbitrary* computable enumeration of the Π₁-sentences that
lists every Π₁-sentence (the paper's "a fixed computable enumeration"), and the `SentEnum.*`
theorems are about an arbitrary computable, repetition-free enumeration of the sentences.

The table of Proposition 12, as the Lean theorems state it:

| | excludes all machines | eff. surely refutable | eff. refutable in the limit | eff. verifiable in the limit |
| --- | --- | --- | --- | --- |
| H1 | no | yes | yes | yes |
| H2 | no | no | yes | no |
| H3 | yes | no | yes | no |
| H4 | yes | yes | yes | yes |

### Sections 4.4–4.5: certificates

| In the paper | Content | Lean | File |
| --- | --- | --- | --- |
| Proposition 13 | H5, given by Tarski witnesses, is a singleton, eff. surely refutable, and excludes all machines; χ_TA has such a format | `prop13_singleton`, `prop13_refutable`, `prop13_excludes`, `prop13_format`; in the paper's representation (y ∈ ℕ^ℕ, σ-enumeration) `SentEnum.H5P_eq_singleton`, `prop13_refutableP`, `prop13_excludesP`, `prop13_formatP` | `Prop13.lean`, `Arith.lean`, `Tarski.lean`, `Reindexing.lean` |
| Theorem 14(a) | Every arithmetical f has an eff. surely refutable certification format | `thm14a`; in the paper's representation `SentEnum.thm14aP` | `Prop13.lean`, `Reindexing.lean` |
| Theorem 14(b) | A non-hyperarithmetic f has no format with a Σ¹₁ (hence eff. surely refutable or verifiable in the limit) hypothesis | `thm14b`, `thm14b_special` | `Hyp1.lean` |
| Theorem 14, full characterization (converse of (b)) | Every hyperarithmetic f has an eff. surely refutable format; hence f is hyperarithmetic ⇔ it has such a format | `thm14_converse`, `thm14_iff` | `Thm14Converse.lean` |
| Corollary 15, W | Recognizing computable well-orderings has no such format | `cor15` | `Hyp2.lean` |
| Corollary 15, O | Neither does recognizing Kleene's O | `cor15_O` | `Hyp3.lean` |

### Unnumbered but proved statements

| In the paper | Lean | File |
| --- | --- | --- |
| H4 (complete extensions of PA) has the cardinality of the continuum | `H4_card` | `Remarks.lean` |
| H3 = H1 ∩ H2 = {χ_T} | `H3_eq_inter` | `Remarks.lean` |
| H2 and H3 are topologically closed, surely refutable by a non-computable method | `H2_closed_refutable`, `H3_closed_refutable` | `Remarks.lean` |
| If f is not computable, the hypothesis of each of its formats excludes machines | `certFormat_excludes` | `Remarks.lean` |
| Theorem 9 fails for unbounded answers (halting-time counterexample) | `unbounded_counterexample` | `Remarks.lean` |
| χ_TA is not computable (the step that cites Tarski in the paper) | `chiTA_not_computable` | `Arith.lean` |
| Tarski: arithmetical truth is not definable | `tarski_undefinability`, `tarski_TA_not_definable` | `Undefinability.lean` |
| 2.4: surely verifiable = open (both directions); the topological limits also hold for effective methods | `surelyVerifiable_iff_isOpen`, `surelyVerifiable_of_eff`, `limitVerifiable_of_eff` | `Background.lean` |
| 2.5: Π⁰₁-classes = sets of paths of computable trees; there is a nonempty Π⁰₁-class with no computable element | `pi01_iff_tree`, `exists_pi01_no_computable` | `Background.lean` |
| 4.4: Lemma 7 in ℕ^ℕ; Π⁰₁ ⇔ eff. surely refutable | `lemma7a_N`, `lemma7b_N`, `effSurelyRefutableN_iff_pi01` | `Background.lean` |
| Remark after Cor. 10: Lemma 8 and Theorem 9 for a finite alphabet | `Alphabet.lemma8_fin`, `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `FiniteAlphabet.lean` |
| A Π₁ quantifier block can be contracted to a single ∀ | `pi1_block` | `Enumerations.lean` |
| H4 has the cardinality of the continuum with the σ-enumeration too | `SentEnum.H4P_card` | `Reindexing.lean` |
| Consistency of 14(a) and 14(b): every arithmetical function is hyperarithmetic | `hyperarithmetic_of_arithmetic` | `Hyp1.lean` |
| W and O are Π¹₁-complete (Π¹₁-hard and in Π¹₁) | `pi11_complete_W`, `pi11_complete_O` | `Hyp3.lean`, `Pi11Complete.lean` |

### Equivalence of the definitional choices with the textbook form

| Statement | Lean | File |
| --- | --- | --- |
| Kleene's normal form theorem: Σ¹₁ in normal form = definable by a Σ¹₁-formula (for sets and for sets of behaviours) | `Normal.kleene_normal_form`, `Normal.kleene_normal_form_cl` | `NormalForm2.lean` |
| Suslin–Kleene: the graph of f is Δ¹₁ ⇔ f ≤_T H(a) for some a ∈ O | `Hyper.suslin_kleene` | `Hyperarithmetic5.lean` |
| Σ¹₁ boundedness theorem | `Hyper.boundedness` | `Hyperarithmetic3.lean` |
| The project's PA calculus and textbook Hilbert-style PA prove the same sentences | `PAEquiv.pa_equivalence` | `PAEquiv5.lean` |

### Provenance of the results

| The paper's statement | Lean theorem | Provenance |
| --- | --- | --- |
| Corollary 10, singleton case | `CantorSpace.cor10`, `CantorSpace.cor10_singleton` | Kelly & Schulte (1995), Lemma 7.B.4 |
| Proposition 13 (truth + least witnesses, Π⁰₁ singleton) | `prop13_singleton`, `prop13_refutable`, `prop13_excludes` | Kelly & Schulte (1995), Lemmas 7.C.5–7.C.6; the authors trace it back to the classical result of Hilbert and Bernays (p. 30) and follow Hinman's (1978, Theorem 4.3) exposition in the proof; here formulated for the sentences of arithmetic and Tarski's truth conditions |
| 14(b), singleton arithmetical case | `thm14b` | Kelly & Schulte (1995), Lemma 9.2 |
| Theorem 14, full characterization | `thm14_converse`, `thm14_iff` | known: Monin & Patey (2019); Kihara, Marcone & Pauly (2020), Corollary 3.3 (the member of a Π⁰₁ singleton is hyperarithmetic) |
| Remark 4.2 (unbounded answers) | `unbounded_counterexample` | consistent with Kelly & Schulte (1995), Theorem 5.1 (infinite observation alphabet) |
| Theorem 9 | `CantorSpace.thm9_limit`, `thm9_refutable` | a consequence of Kreisel's (1959) observation (a countable Π⁰₁ class has a computable member; Cenzer 1999); the application to non-singleton mechanism hypotheses is the paper's |
| Theorems 1–6 | see Appendix A of the paper | applications of known results, or elementary |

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
- **Theorem 14(b)** (`Hyp1.lean`). The earlier version of the paper used Kreisel's basis
  theorem; the current version uses the same direct Σ¹₁ argument as the formalization
  (`hyperarithmetic_of_format`), together with the Suslin–Kleene theorem. Since Φ^y = f for every y ∈ H, both the graph of f and its complement are directly Σ¹₁, so f
  is hyperarithmetic (Δ¹₁).
- **Theorem 14, full characterization (converse of (b))** (`Thm14Converse.lean`). The graph of f is Σ¹₁:
  f(n) = m ⇔ ∃z ∀k B((n, m), z↾k). A behaviour carries a value for every n together with a
  witness z; H = "every value has a valid witness" is a Π⁰₁ class, nonempty (true values with
  their witnesses), and each of its elements carries exactly f.
- **Corollary 15** (`Hyp2.lean`, `Hyp3.lean`). The paper takes it by citation that W and O are
  not hyperarithmetic. Here this is proved, and in a stronger form: neither is Σ¹₁.
  - Universal Σ¹₁ set → diagonal set → computable reduction.
  - For W via the Kleene–Brouwer ordering of trees.
  - For O via the recursion theorem: for every tree node we build a notation 3·5^h that is in O
    exactly when the subtree below the node is well-founded.

### Where the formal proof takes a different route

The statements are the same; only some proofs replace a cited theorem by a direct argument.

| The paper's citation | In the formalization |
| --- | --- |
| Tarski: truth is not definable, hence χ_TA is not computable | reduction to the halting problem (undefinability is also proved separately) |
| Π⁰₂-completeness of Tot (H2, 4th column) | direct diagonalization with the recursion theorem |
| Gödel–Rosser (H4) | a direct form of the Rosser argument |
| de Leeuw–Moore–Shannon–Shapiro / Sacks (4(b)) | Sacks's proof |
| Kreisel's basis theorem (14(b), earlier version of the paper) | the current version uses the same direct Σ¹₁ argument as the formalization (`hyperarithmetic_of_format`), together with the Suslin–Kleene theorem |
| Sacks: W and O are not hyperarithmetic (15) | full proof, in a stronger form |

---

## 4. Deviations from the text of the paper

These are modelling decisions; the report justifies each of them.

- **Σ¹₁ and hyperarithmetic.** Σ¹₁ is defined by Kleene's normal form (∃z ∈ ℕ^ℕ ∀k, a
  computable condition on z↾k), and a hyperarithmetic function is one whose graph is Δ¹₁. Their
  equivalence with the textbook form is proved: Kleene's normal form theorem
  (`NormalForm2.lean`) and the Suslin–Kleene theorem with the constructed hyperarithmetic
  hierarchy (`Hyperarithmetic5.lean`).
- **Kolmogorov complexity.** Proved with two measures: the code number of the program and the
  bit length of the code. The formal system is modelled abstractly: a sound, computable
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
- **Turing functional.** A use-principle, initial-segment definition (Mathlib has no oracle
  machine model). Computability: Mathlib's `Computable` notion, on the basis of the
  Church–Turing thesis.
- **Program indices.** Those of Mathlib's `Code` coding (W, O, in Corollary 15); the statements
  refer to this numbering.

## 5. What is not formalized

Every mathematical statement of the documentation is machine-proved, including the equivalence of
the definitional choices with the textbook form. Not formalized:

- **The remark on models of ZFC next to Theorem 5** (Hamkins–Linetsky–Reitz). The paper only
  cites it as well; formalizing it would require model theory of ZFC, which Mathlib does not
  have.
- **Oracle Turing machines ↔ use-principle functional, `Code` ↔ Turing machine.** A standard
  choice of model; Section 2.2 of the paper also appeals to the Church–Turing thesis.

---

## 6. Reliability

**Rules the project follows:**
- no `sorry` and no custom axiom;
- every theorem is followed by `#print axioms`, and only the axioms `propext`, `Classical.choice`
  and `Quot.sound` occur;
- above every theorem a comment states its counterpart in the paper and the deviation;
- no statement is weakened silently.

**Machine verification** (`verification/verify.sh`, a single command, about 3 minutes):

| Step | Result |
| --- | --- |
| Clean rebuild | no errors |
| Theorems / `#print axioms` / outputs | 1055 / 1055 / 1055, matching per file as well |
| Forbidden keywords (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, …) | none |
| Axiom audit on all 3632 `Describability.*` declarations of the compiled environment (including definitions and generated auxiliary theorems) | only the three allowed ones |
| Kernel replay (`leanchecker`), all 44 modules | no errors |
| Independent external kernel (`nanoda`, Rust): the full dependency closure, 38 392 declarations | no errors |

**Content review.** Machine verification guarantees the correctness of the proofs, not that the
Lean statement says what the paper says. Three independent reviews compared this against the text
of the paper. None found a statement weaker than or different from the paper's, a contradictory
hypothesis, or a trivially true conclusion. The gaps found (five unnumbered statements, outdated
comments) were filled. In Round 9 the claims of the documentation that had no proof (e.g. "only a
renaming", "can be contracted to one quantifier", "Π¹₁-complete") were either proved or
reworded. Sample instances confirm that the definitions are nonempty: for example W ≠ ∅, 2 ∈ O,
H4 ≠ ∅, and the hypotheses of Theorem 9 can be satisfied together.

---

## 7. Building and verification

Requirement: [elan](https://github.com/leanprover/elan). The `lean-toolchain` file pins Lean
4.37.1, and `lakefile.toml` pins Mathlib `v4.37.1`.

```bash
git clone https://github.com/robertlakatos/describability.git
cd describability
lake exe cache get          # precompiled Mathlib (instead of building from source)
lake build                  # build the project, with the #print axioms outputs
./verification/verify.sh   # the full machine verification (6 steps)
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
│   ├── Prop13.lean           Proposition 13, certification format, 14(a)
│   ├── Hyp1.lean             Σ¹₁, Δ¹₁, hyperarithmetic; 14(b)
│   ├── Thm14Converse.lean    converse of 14(b): hyperarithmetic ⇔ eff. surely refutable format
│   ├── Hyp2.lean             universal Σ¹₁ set, Kleene–Brouwer, W; Corollary 15 (W)
│   ├── Hyp3.lean             Kleene's O; Corollary 15 (O); W, O Π¹₁-hard
│   ├── Pi11Complete.lean    W, O in Π¹₁, hence Π¹₁-complete
│   ├── Remarks.lean     the paper's unnumbered statements
│   ├── Background.lean           background claims of Sections 2.4–2.5, 4.4 (open sets, trees, ℕ^ℕ)
│   ├── Undefinability.lean   Tarski's undefinability theorem
│   ├── FiniteAlphabet.lean       Lemma 8 and Theorem 9 for a finite alphabet
│   ├── Enumerations.lean       Lemma 11, Proposition 12 H1–H3 for an arbitrary Π₁-enumeration
│   ├── Reindexing.lean      H4, H5, 14(a) in the paper's σ-enumeration representation
│   ├── NormalForm1.lean, NormalForm2.lean   Kleene's normal form theorem (second-order arithmetic)
│   ├── Hyperarithmetic1–5.lean   hyperarithmetic hierarchy, boundedness theorem, Suslin–Kleene
│   └── PAEquiv1–5.lean         equivalence of the PA calculus with textbook Hilbert-style PA
├── verification/
│   ├── verify.sh          the full machine verification
│   ├── AxiomAudit.lean       axiom audit for every declaration
│   └── Names.lean            name list for the independent kernel's export
├── .github/workflows/        CI: build and full machine verification on every push
├── lakefile.toml
└── lean-toolchain
```

## References

- Kelly, K. T., Schulte, O. (1995). The computable testability of theories making uncomputable
  predictions. *Erkenntnis* 43, 29–66.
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
