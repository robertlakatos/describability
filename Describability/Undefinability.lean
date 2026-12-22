import Describability.Prop12H4

/-!
# Tarski's undefinability theorem

In the proof of Proposition 13 (and in the remark after Theorem 5) the paper cites Tarski's (1936)
theorem: "arithmetical truth is not definable" in the language of arithmetic. Proposition 13 only
needs the consequence (χ_TA is not computable, `chiTA_not_computable`); here we also prove
the theorem itself, with the usual diagonal lemma.

**Claim.** There is no formula τ(x) (with a single free variable) such that for every sentence σ,
τ(⌜σ⌝) is true exactly when σ is true (`tarski_undefinability`).

**Proof.** The diagonal function d(⌜φ⌝) = ⌜φ(⌜φ⌝)⌝ is primitive recursive (because substitution
and the Gödel numbering are), so its graph is definable by a formula D(y, x) (`repr_of_primrec'`).
Let δ(x) := ∃y (D(y, x) ∧ ¬τ(y)) and σ := δ(⌜δ⌝). Then σ ⇔ ¬τ(d(⌜δ⌝)) = ¬τ(⌜σ⌝) ⇔ ¬σ.
-/

namespace Describability

open Formula

/-! The congruence lemmas (`Term.eval_congr`, `Formula.sat_congr`: the truth of a formula depends
only on its free variables) are in `Prop12H4.lean`. -/

/-! ## The diagonal function -/

/-- d(n) = ⌜φ(n)⌝, where φ = dec(n) and the numeral of n is substituted for the free variable of
index 0. -/
def diag (n : ℕ) : ℕ := Formula.enc ((Formula.dec n).inst 0 n)

-- Auxiliary lemma for Tarski's theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_diag : Primrec diag :=
  Formula.primrec_enc.comp (Formula.primrec_inst.comp Primrec.id
    (Primrec.pair Formula.primrec_dec (Primrec.const 0)))

#print axioms Describability.primrec_diag

-- Auxiliary lemma for Tarski's theorem; no separate counterpart in the paper (formalization tool).
theorem diag_enc (φ : Formula) : diag (Formula.enc φ) = Formula.enc (φ.inst 0 (Formula.enc φ)) := by
  simp [diag, Formula.dec_enc]

#print axioms Describability.diag_enc

/-- The graph of the diagonal function is definable: D(y, x) ⇔ y = d(x). -/
theorem exists_diagF : ∃ D : Formula, D.ClosedBelow 2 ∧ ∀ ρ, Sat ρ D ↔ ρ 0 = diag (ρ 1) := by
  obtain ⟨D, hc, hs⟩ := repr_of_primrec' (Nat.Primrec'.prim_iff₁.2 primrec_diag)
  refine ⟨D, hc, fun ρ => ?_⟩
  rw [hs]
  simp [envV]

#print axioms Describability.exists_diagF

/-! ## Tarski's theorem -/

/-- In the paper: Tarski's theorem, cited in the proof of Proposition 13 and in the remark after
Theorem 5: arithmetical truth is not definable in the language of arithmetic. There is no formula
τ with a single free variable (of index 0) such that for every sentence σ,
τ(⌜σ⌝) ⇔ σ is true. -/
theorem tarski_undefinability :
    ¬ ∃ τ : Formula, τ.ClosedBelow 1 ∧ ∀ σ : Formula, σ.ClosedBelow 0 →
      (Sat (scons (Formula.enc σ) ρ₀) τ ↔ Sat ρ₀ σ) := by
  rintro ⟨τ, hτc, hτ⟩
  obtain ⟨D, hDc, hD⟩ := exists_diagF
  -- δ(x) := ∃y (D(y, x) ∧ ¬τ(y)); under the ∃: 0 = y, 1 = x
  let δ : Formula := .ex (.and D (.neg τ))
  have hδc : δ.ClosedBelow 1 := ⟨hDc, closedBelow_mono hτc (by omega)⟩
  have hδ : ∀ a, Sat (scons a ρ₀) δ ↔ ¬ Sat (scons (diag a) ρ₀) τ := by
    intro a
    simp only [δ, sat_ex, sat_and, sat_neg, hD]
    constructor
    · rintro ⟨b, hb, hnb⟩
      simp only [scons] at hb
      subst hb
      intro h
      apply hnb
      refine (sat_congr hτc fun i hi => ?_).1 h
      have : i = 0 := by omega
      subst this
      rfl
    · intro h
      refine ⟨diag a, by simp [scons], fun h' => h ?_⟩
      refine (sat_congr hτc fun i hi => ?_).1 h'
      have : i = 0 := by omega
      subst this
      rfl
  let σ : Formula := δ.inst 0 (Formula.enc δ)
  have hσc : σ.ClosedBelow 0 := closedBelow_inst _ hδc
  have hσ : Sat ρ₀ σ ↔ ¬ Sat ρ₀ σ := by
    calc Sat ρ₀ σ ↔ Sat (scons (Formula.enc δ) ρ₀) δ := by
          rw [sat_inst, Sentence.insertAt_zero_ρ₀]
      _ ↔ ¬ Sat (scons (diag (Formula.enc δ)) ρ₀) τ := hδ _
      _ ↔ ¬ Sat (scons (Formula.enc σ) ρ₀) τ := by rw [diag_enc]
      _ ↔ ¬ Sat ρ₀ σ := by rw [hτ σ hσc]
  by_cases h : Sat ρ₀ σ
  · exact hσ.1 h h
  · exact h (hσ.2 h)

#print axioms Describability.tarski_undefinability

/-- The same, stated for the set of codes: the set of codes of true sentences (TA) is not
definable, i.e. there is no τ(x) such that for every n, τ(n) ⇔ n is the code of a true sentence. -/
theorem tarski_TA_not_definable :
    ¬ ∃ τ : Formula, τ.ClosedBelow 1 ∧ ∀ n : ℕ,
      (Sat (scons n ρ₀) τ ↔ (Formula.dec n).ClosedBelow 0 ∧ Sat ρ₀ (Formula.dec n)) := by
  rintro ⟨τ, hτc, hτ⟩
  apply tarski_undefinability
  refine ⟨τ, hτc, fun σ hσ => ?_⟩
  rw [hτ, Formula.dec_enc]
  exact ⟨fun h => h.2, fun h => ⟨hσ, h⟩⟩

#print axioms Describability.tarski_TA_not_definable

end Describability
