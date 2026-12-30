# Ambiguities in the Blind Specification Task

1. **Topological vs. Effective Testability (A.3)**: 
   The text defines core testability concepts (verifiable with certainty, in the limit, etc.) and then states: "If M may be an arbitrary function, we speak of *topological* testability; if M must be computable, of *effective* testability." 
   *Choice*: In the formalization skeleton, I chose to create explicitly named distinct predicates (e.g., `verifiable_in_the_limit` vs. `effectively_verifiable_in_the_limit`) rather than a single definition parameterized by a computability class. 
   *Reason*: This more closely mirrors the phrasing in the theorems (e.g., Theorem 9 explicitly says "effectively verifiable in the limit"), keeping the theorem statements easier to read for a mathematician.

2. **Hyperarithmetical Functions (B.14)**: 
   Theorem 14 relies on the concept of `f: ℕ → ℕ` being "hyperarithmetical". Section A.5 notes that by the Suslin-Kleene theorem, these are exactly the $\Delta^1_1$ properties.
   *Choice*: The exact formulation of this property was left abstract in the initial theorem skeleton. When fully formalized, one must choose between defining it via computable well-orderings (Kleene's $\mathcal{O}$) or directly as $\Delta^1_1$ definability.
   *Reason*: Lean 4's Mathlib might not have a single standard `Hyperarithmetical` predicate for functions yet, requiring a choice of which equivalent mathematical definition to use as the primary one.

3. **Witness Formats and Turing Functionals (B.13)**:
   A witness format is defined as a pair `(Φ, H)` where `Φ` is a Turing functional. 
   *Choice*: The application of `Φ` to an oracle `y ∈ ℕ^ℕ` to compute a total function `f` can be formalized using relative partial recursive functions (`Partrec` with an oracle).
   *Reason*: The text is informal about the exact execution model of the functional. Using standard relative computability from Mathlib is the most robust choice, though it requires adapting the domains from sequences to standard Mathlib types.
