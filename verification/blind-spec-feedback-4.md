# Feedback on the second part, last round: one file, `Challenge5.lean`

Your specification now compiles. Of the 81 requested statements 73 have been proved and accepted. Only the statements below are left. Please write them in **one new file, `Challenge5.lean`**. Do not change the other files.

The rules of the task still apply: only the text and Mathlib; no web search, no repository; no placeholders; every theorem ends in `:= by sorry`; a docstring with the quoted sentence above every definition and theorem.

## Form of the file

- Start with `import Challenge4b`, and put everything into `namespace Part5`, because some of the names already exist.
- You may use the definitions of all your earlier files, except the structures `PartialComputableIndexing` and `OracleProgramEnumeration` and everything that takes one of them as a parameter. Write new versions of those definitions in `Part5`.
- The definitions for Theorem 3 were removed from `Challenge2b.lean`, because they did not compile. Only `BinaryProgram`, `BinaryPrinter` and `PrintsSequence` are left there.

## Why these statements are open

These facts have been proved in Lean:

1. **`UniversalBinaryPrinter`, `PartialComputableIndexing` and `OracleProgramEnumeration` have no instance.** Each asks for a total computable function (`Computable`, with values in `Option`) that is universal for all such functions, and diagonalization excludes this. So `spec_3`, `spec_3_data`, `spec_15_W`, `spec_15_O`, `spec_18d_O`, `spec_22d` and `spec_22d_halting` say nothing.
2. **`ComplexityClaim` cannot be encoded**, because it contains every infinite sequence.
3. **`spec_21d` is false**: it also transfers Theorem 9 to hypotheses whose complement is verified with reliability p.

**Requirement:** if a theorem takes a structure, or a property of a machine or system, as a parameter, add a theorem `nonempty_…` stating that an instance exists. No such theorem is needed for a concrete object. Rule 6 applies: use Mathlib's own notions wherever they exist, for example for partial computable functions and their programs.

## The text

These wordings are final and replace the earlier ones.

**A.8:**

> **Complexity.** A program is a finite binary string. The fixed universal machine imitates every other machine, with programs longer by at most a constant that depends on the machine. Of the system F we use only that its theorems of the form “KC(x) > m” can be enumerated by a machine and are true.
>
> **Indices of programs.** φ₀, φ₁, … is the usual enumeration of the partial computable functions. If φ_e gives 0 or 1 on every input, the relation it computes is: a ≤ b if φ_e(⟨a, b⟩) = 1. The field of the ordering consists of the numbers a with a ≤ a; the relation can hold only between elements of the field.
>
> **Kleene’s O.** The smallest system of notations with the following properties. 1 ∈ O. If a ∈ O, then 2^a ∈ O and a <_O 2^a. If φ_e(n) ∈ O and φ_e(n) <_O φ_e(n+1) for every n, then 3·5^e ∈ O and φ_e(n) <_O 3·5^e for every n. The relation a <_O b is transitive.
>
> **Jump.** x′ is the halting problem relative to x: the set of programs that halt given x. ∅′ is the halting problem, and ∅″ is its jump.

**B.3:**

> KC(x) is the length of the shortest program that prints the finite bit string x on a fixed universal machine (Kolmogorov, 1965).
>
> **Theorem 3** (Chaitin, 1974, applied)**.** For every formal system F there is a constant c_F such that F proves the statement “KC(x) > c_F” for no specific finite sequence x. In particular, F proves of no observed data ω↾n that producing them requires a program longer than c_F bits.

**B.15:**

> **Corollary 15.** Let W be the set of those indices e for which the binary relation computed by φ_e is a well-ordering. W is Π¹₁-complete, so it is not Σ¹₁, hence not hyperarithmetical (Sacks, 1990); therefore the ability of the respondent to recognize which computable orderings are well-orderings has, in any witness format, no version that is effectively refutable with certainty or verifiable in the limit. The same holds for the recognition of Kleene’s notation system O, because O is also Π¹₁-complete (Sacks, 1990).

**B.18:**

> (c) With yes–no answers the hypothesis {χ} is refutable with certainty relative to x exactly if χ ≤_T x. The same condition characterizes when {χ} is verifiable in the limit relative to x. Theorem 9 also holds relative to x for hypotheses that contain no sequence computable from x.
>
> (d) The function f has a witness format that is effectively refutable with certainty or verifiable in the limit relative to x exactly if f is hyperarithmetical in x (Moschovakis, 2009, 4A.8; Kihara, Marcone and Pauly, 2020, Corollary 3.4). Thus every f is certifiable for a judge with a suitable oracle, including the recognition of Kleene’s O.

**B.21:**

> (d) Let p > 1/2. If a computable judge using randomness verifies with reliability p a non-empty hypothesis H that has no computable element, then H contains continuum many behaviours. Such a judge therefore verifies no hypothesis of this kind with fewer than continuum many elements. f has a witness format in which H can be verified in this way exactly if f is hyperarithmetical. This is the counterpart of Theorem 9, Corollary 10 and Theorem 14. For verification with probability 1 in the sense of (c), Theorem 9 does not hold: there is a non-computable χ for which {χ} can be verified in this way by a computable judge.
>
> (e) For respondents without memory all this is also true of questioning judges: for every questioning judge that uses randomness there is a passive judge that settles on “yes” for exactly the same sequences of tosses.

**B.22:**

> (d) K is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥_T ∅″. The halting problem is an example.

## The statements

| Name | Sentence |
| --- | --- |
| `spec_3` | Theorem 3, first sentence |
| `spec_3_data` | Theorem 3, the sentence about observed data |
| `spec_15_W` | Corollary 15 for W, including Π¹₁-completeness |
| `spec_15_O` | Corollary 15 for O, including Π¹₁-completeness |
| `spec_18c_refutable` | 18(c), first sentence. The earlier `spec_18c` joins the two sentences with "or", so it does not state each of them. |
| `spec_18c_limit` | 18(c), second sentence |
| `spec_18d_O` | 18(d), the recognition of Kleene’s O |
| `spec_21d_thm9`, `spec_21d_cor10`, `spec_21d_thm14` | 21(d), the first three sentences. The last sentence (`spec_21d_fails`) is finished. |
| `spec_21e_computable` | 21(e) for computable judges: "all this" includes (a) and (d), which speak of computable judges. The earlier `spec_21e` has no computability condition. |
| `spec_22d` | 22(d), first sentence |
| `spec_22d_halting` | 22(d), second sentence |

Together with the file, please add a short section "Challenge5" to `ambiguities2.md` with your interpretation choices.
