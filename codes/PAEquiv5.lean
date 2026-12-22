import Describability.PAEquiv3
import Describability.PAEquiv4

/-!
# Equivalence of the PA calculus and textbook PA — Part 5: the main theorem

**Main theorem** (`pa_equivalence`): for every sentence σ (σ.ClosedBelow 0), the textbook
Hilbert-style PA (`HProv`, see `PAEquiv2.lean`) proves σ if and only if the project's sequent
calculus (`Prov [σ]`, `PA2.lean`) does.

In fact we prove something stronger: the equivalence also holds for arbitrary formulas (with free
variables) (`hprov_iff_prov`), and even for sequents: `Prov Γ ↔ HProv (⋁Γ)` (`prov_iff_hs`).

The two directions of the proof:
* (→) `prov_of_hprov` (`PAEquiv3.lean`): the sequent calculus derives the Hilbert axioms
  (among them the <-definition, by induction from L1–L3), and is closed under MP and Gen;
* (←) `hs_of_prov` (`PAEquiv2.lean`): every sequent rule can be simulated in the Hilbert system
  (Kalmár lemma + deduction theorem, quantifier axioms, Leibniz scheme, induction scheme), and L1–L3
  are derivable from the <-definition by induction (`hprov_baseAx`, `PAEquiv4.lean`).
-/

namespace Describability

namespace PAEquiv

open Formula Term

/-- Automatic closing of subset goals. -/
local macro "subs" : term =>
  `(by intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hx ⊢; tauto)

/-- In the paper: Proposition 12 and row H4 refer to provability in "PA"; the project formalizes
this with the `Prov` sequent calculus. This theorem is the (←) direction for formulas: if the
sequent calculus proves φ, then so does textbook Hilbert-style PA. -/
theorem hprov_of_prov {φ : Formula} (h : Prov [φ]) : HProv φ :=
  (hs_single_iff φ).1 (hs_of_prov hprov_baseAx h)

#print axioms Describability.PAEquiv.hprov_of_prov

/-- In the paper: fixing the notion of "PA" (the paper does not name a calculus). The two
formalizations prove the same formulas (also formulas with free variables). -/
theorem hprov_iff_prov (φ : Formula) : HProv φ ↔ Prov [φ] :=
  ⟨prov_of_hprov, hprov_of_prov⟩

#print axioms Describability.PAEquiv.hprov_iff_prov

/-- In the paper: fixing the notion of "PA". **Main theorem:** for every sentence σ, textbook
Hilbert-style PA (Łukasiewicz axioms, ∧-schemes, quantifier and equality axioms, MP, Gen;
Q1–Q6, the <-definition, induction scheme) proves σ if and only if the project's
sequent calculus (`Prov`, Q1–Q6, L1–L3, induction rule) proves it. -/
theorem pa_equivalence (σ : Formula) (_hσ : σ.ClosedBelow 0) : HProv σ ↔ Prov [σ] :=
  hprov_iff_prov σ

#print axioms Describability.PAEquiv.pa_equivalence

/-! ## Sequent-level equivalence -/

-- Auxiliary lemma for unfolding a disjunction in the sequent calculus; no separate counterpart in the paper (formalization tool).
theorem prov_of_disj : ∀ (Γ : List Formula) {Δ : List Formula}, Prov (disj Γ :: Δ) → Prov (Γ ++ Δ)
  | [], Δ, h => by
    have hn : Prov (neg bot :: Δ) :=
      prov_nand (prov_swap (prov_nn (prov_em' (eq .zero .zero) Δ)))
    exact prov_cut bot h hn
  | φ :: Γ, Δ, h => by
    have h1 : Prov (Formula.or φ (disj Γ) :: φ :: disj Γ :: Δ) := prov_mono h subs
    have h2 : Prov (neg (Formula.or φ (disj Γ)) :: φ :: disj Γ :: Δ) :=
      prov_nn (prov_and (prov_em φ (disj Γ :: Δ)) (prov_mono (prov_em (disj Γ) []) subs))
    have h3 : Prov (φ :: disj Γ :: Δ) := prov_cut _ h1 h2
    have h4 := prov_of_disj Γ (Δ := φ :: Δ) (prov_swap h3)
    exact prov_mono h4 subs

#print axioms Describability.PAEquiv.prov_of_disj

/-- No separate counterpart in the paper; the main theorem for sequents: Γ is provable in the
sequent calculus if and only if ⋁Γ is provable in textbook PA. -/
theorem prov_iff_hs (Γ : List Formula) : Prov Γ ↔ HS Γ := by
  constructor
  · exact hs_of_prov hprov_baseAx
  · intro h
    have := prov_of_disj Γ (Δ := []) (prov_of_hprov h)
    simpa using this

#print axioms Describability.PAEquiv.prov_iff_hs

/-! ## Sanity-check examples -/

/-- No separate counterpart in the paper; sanity-check example: textbook PA (directly in the
Hilbert system, by induction) proves the sentence ∀x (0 + x = x). -/
theorem hprov_zero_add : HProv (all (eq (add .zero (.var 0)) (.var 0))) :=
  (hs_single_iff _).1 hs_zero_add_all

#print axioms Describability.PAEquiv.hprov_zero_add

/-- No separate counterpart in the paper; sanity-check example: textbook PA proves the sentence
2 + 2 = 4 (via the main theorem and the numeral lemma of the sequent calculus). -/
theorem hprov_two_add_two :
    HProv (eq (add (Term.numeral 2) (Term.numeral 2)) (Term.numeral 4)) :=
  hprov_of_prov (prov_num_add 2 2 [])

#print axioms Describability.PAEquiv.hprov_two_add_two

/-- No separate counterpart in the paper; corollary: textbook PA also proves every true
Δ₀-sentence, and the negation of every false Δ₀-sentence (transfer of `delta0_complete`). -/
theorem hprov_delta0 {φ : Formula} (hd : IsD0 φ) (hc : φ.ClosedBelow 0) :
    (Sat ρ₀ φ → HProv φ) ∧ (¬ Sat ρ₀ φ → HProv (neg φ)) := by
  have := delta0_complete φ.size φ rfl hd hc
  exact ⟨fun h => hprov_of_prov (this.1 h), fun h => hprov_of_prov (this.2 h)⟩

#print axioms Describability.PAEquiv.hprov_delta0

end PAEquiv

end Describability
