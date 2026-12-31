# Feedback on `Challenge5.lean`: please write one new file, `Challenge6.lean`

The attached file `spec-files.txt` contains all your earlier specification files, `Challenge.lean` to `Challenge5.lean`, in their present form. The previous time some of them were not available to you. Please read them first: most of the corrections below can be made with definitions you already have.

**Finished:** `spec_21d_thm9`, `spec_21d_cor10` and `spec_21d_thm14` are true and will be kept word for word. Please do not repeat them.

**Open:** the ten statements in the table at the end. In `Challenge5.lean` they are false or empty, or the file does not compile. These are facts proved in Lean, not opinions. In every case the definition differs from the text; the text itself is correct.

The rules of the task still apply: only the text and Mathlib; no web search, no repository; no placeholders; every theorem ends in `:= by sorry`; a docstring with the quoted sentence above every definition and theorem.

## Form of the file

- Start with `import Challenge4b` and use `namespace Part6`. Do not import `Challenge5`.
- **No structure for a universal machine, for an enumeration of programs or for an enumeration of oracle programs may be a parameter of a theorem.** These are fixed objects in the text: "a fixed universal machine", "the usual enumeration", "the set of programs that halt given x". Define them as concrete objects. Use Mathlib's notions where they exist, and define the others completely. Then no `nonempty_…` theorem is needed for them.
- The only structure that Theorem 3 quantifies over is the formal system F. For it, add `nonempty_…`.
- Reuse the definitions of `Challenge.lean` to `Challenge4b.lean`, except `PartialComputableIndexing`, `OracleProgramEnumeration` and everything that depends on them.

## What was proved about `Challenge5.lean`

1. **`UniversalBinaryPrinter` still has no instance.** `output` is a total computable function with values in `Option`, so one can decide whether a program gives an output at a given position. A machine that prints a finite string is a partial computable function: some programs never halt. Note also that `sInf` of the empty set is 0.
2. **`PartialComputableIndexing` allows an enumeration in which no program ever halts.** Nothing requires that every partial computable function occurs in it. For this instance `spec_15_W` and `spec_15_O` are false.
3. **`WellOrderingIndex` does not require that any two elements of the field are comparable.** Its last clause is always true, because `b = a` satisfies it.
4. **In `KleeneNotationSystem` the clause "φ_e(n) <_O 3·5^e for every n" is missing.** The field name `notation` is a Lean keyword.
5. **`spec_18c_refutable` and `spec_18c_limit` are false** because of the new definitions `RelativeCertainRefuter` and `RelativeLimitDecides`. Your `Challenge3.lean` already has `RelRefutesWithCertainty` and `RelVerifiesInLimit`, which have been checked.
6. **`spec_21e_computable` is false.** With `ComputableQuestioningJudge` every questioning judge is "computable", because the procedures may change an answer when they see more coin tosses. Compare it with `ComputableRandomizedMethod` in `Challenge.lean`.
7. **`OracleProgramEnumeration` allows an enumeration in which no program halts.** Then every oracle is high, and `spec_22d` is false. `spec_18d_O` and `spec_22d_halting` are true, but only because they hold for any set and any enumeration.

## The text

These wordings are final.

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

> (c) With yes–no answers the hypothesis {χ} is refutable with certainty relative to x exactly if χ ≤_T x. The same condition characterizes when {χ} is verifiable in the limit relative to x.
>
> (d) The function f has a witness format that is effectively refutable with certainty or verifiable in the limit relative to x exactly if f is hyperarithmetical in x (Moschovakis, 2009, 4A.8; Kihara, Marcone and Pauly, 2020, Corollary 3.4). Thus every f is certifiable for a judge with a suitable oracle, including the recognition of Kleene’s O.

**B.21:**

> (e) For respondents without memory all this is also true of questioning judges: for every questioning judge that uses randomness there is a passive judge that settles on “yes” for exactly the same sequences of tosses.

**B.22:**

> (d) K is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥_T ∅″. The halting problem is an example.

## The statements

| Name | Sentence |
| --- | --- |
| `spec_3` | Theorem 3, first sentence |
| `spec_3_data` | Theorem 3, the sentence about observed data |
| `spec_15_W` | Corollary 15 for W: all its clauses (Π¹₁-complete, not Σ¹₁, not hyperarithmetical, no witness format of either kind), as in `Challenge2c.lean` |
| `spec_15_O` | The same for O |
| `spec_18c_refutable` | 18(c), first sentence |
| `spec_18c_limit` | 18(c), second sentence |
| `spec_18d_O` | 18(d), the recognition of Kleene’s O: a witness format for a suitable oracle, as in `Challenge3b.lean` |
| `spec_21e_computable` | 21(e) for computable judges |
| `spec_22d` | 22(d), first sentence |
| `spec_22d_halting` | 22(d), second sentence |

If the file gets longer than 300 lines, split it into `Challenge6.lean` and `Challenge6b.lean`. Before you hand it over, please go through the seven points above and say for each of them how the new file deals with it. If you can run Lean 4.37.1 with Mathlib v4.37.1, please compile the file; if not, say so. Add a short section "Challenge6" to `ambiguities2.md`.
