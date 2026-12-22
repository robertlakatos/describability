import Describability.PA3

/-!
# Equivalence of the PA calculus and textbook (Hilbert-style) PA — Part 1: propositional logic

The derivation system of `PA2.lean` is a one-sided Tait sequent calculus with cut, with the `baseAx`
axioms (Q1–Q6, L1–L3) and an induction rule. The `PAEquiv*.lean` files prove that it proves exactly
the same sentences as a textbook Hilbert-style PA.

This first part is the propositional core of the Hilbert system:

* **propositional axioms** (Łukasiewicz A1–A3 and three ∧-schemes); implication is the `imp`
  abbreviation of `PA2.lean` (φ → ψ := ¬φ ∨ ψ = ¬(¬¬φ ∧ ¬ψ)):
  - A1: φ → (ψ → φ);
  - A2: (φ → (ψ → χ)) → ((φ → ψ) → (φ → χ));
  - A3: (¬ψ → ¬φ) → (φ → ψ);
  - K1: (φ ∧ ψ) → φ, K2: (φ ∧ ψ) → ψ, K3: φ → (ψ → (φ ∧ ψ));
* `PDer Γ φ`: derivation from the hypothesis list Γ, the only rule is modus ponens;
* the deduction theorem, and the **Kalmár lemma**: every propositional tautology (evaluated
  according to ¬, ∧, treating every other formula — =, <, ∃ — as an atom) is derivable.
-/

namespace Describability

namespace PAEquiv

open Formula

/-! ## The propositional axioms and derivations -/

/-- The propositional axiom schemes: Łukasiewicz A1–A3 and the ∧-schemes. -/
inductive PAx : Formula → Prop
  | a1 (φ ψ : Formula) : PAx (imp φ (imp ψ φ))
  | a2 (φ ψ χ : Formula) : PAx (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | a3 (φ ψ : Formula) : PAx (imp (imp (neg ψ) (neg φ)) (imp φ ψ))
  | k1 (φ ψ : Formula) : PAx (imp (and φ ψ) φ)
  | k2 (φ ψ : Formula) : PAx (imp (and φ ψ) ψ)
  | k3 (φ ψ : Formula) : PAx (imp φ (imp ψ (and φ ψ)))

/-- Propositional derivation from the hypotheses Γ (axioms, hypotheses, modus ponens). -/
inductive PDer (Γ : List Formula) : Formula → Prop
  | hyp {φ : Formula} : φ ∈ Γ → PDer Γ φ
  | ax {φ : Formula} : PAx φ → PDer Γ φ
  | mp {φ ψ : Formula} : PDer Γ (imp φ ψ) → PDer Γ φ → PDer Γ ψ

-- Auxiliary lemma for weakening the hypotheses; no separate counterpart in the paper (formalization tool).
theorem pder_mono {Γ Δ : List Formula} {φ : Formula} (h : PDer Γ φ) (hs : ∀ x ∈ Γ, x ∈ Δ) :
    PDer Δ φ := by
  induction h with
  | hyp hm => exact PDer.hyp (hs _ hm)
  | ax ha => exact PDer.ax ha
  | mp _ _ ih1 ih2 => exact PDer.mp ih1 ih2

#print axioms Describability.PAEquiv.pder_mono

-- Auxiliary lemma for φ → φ; no separate counterpart in the paper (formalization tool).
theorem pder_id (Γ : List Formula) (φ : Formula) : PDer Γ (imp φ φ) :=
  PDer.mp (PDer.mp (PDer.ax (PAx.a2 φ (imp φ φ) φ)) (PDer.ax (PAx.a1 φ (imp φ φ))))
    (PDer.ax (PAx.a1 φ φ))

#print axioms Describability.PAEquiv.pder_id

-- Auxiliary lemma for the deduction theorem; no separate counterpart in the paper (formalization tool).
theorem pder_ded {Γ : List Formula} {a φ : Formula} (h : PDer (a :: Γ) φ) : PDer Γ (imp a φ) := by
  induction h with
  | hyp hm =>
    rename_i ψ
    rcases List.mem_cons.1 hm with rfl | hm
    · exact pder_id Γ _
    · exact PDer.mp (PDer.ax (PAx.a1 ψ a)) (PDer.hyp hm)
  | ax hax =>
    rename_i ψ
    exact PDer.mp (PDer.ax (PAx.a1 ψ a)) (PDer.ax hax)
  | mp _ _ ih1 ih2 =>
    exact PDer.mp (PDer.mp (PDer.ax (PAx.a2 _ _ _)) ih1) ih2

#print axioms Describability.PAEquiv.pder_ded

-- Auxiliary lemma for ¬¬φ → φ; no separate counterpart in the paper (formalization tool).
theorem pder_dne (Γ : List Formula) (φ : Formula) : PDer Γ (imp (neg (neg φ)) φ) := by
  apply pder_ded
  have h0 : PDer (neg (neg φ) :: Γ) (neg (neg φ)) := PDer.hyp (by simp)
  have h1 : PDer (neg (neg φ) :: Γ) (imp (neg (neg (neg (neg φ)))) (neg (neg φ))) :=
    PDer.mp (PDer.ax (PAx.a1 _ _)) h0
  have h2 : PDer (neg (neg φ) :: Γ) (imp (neg φ) (neg (neg (neg φ)))) :=
    PDer.mp (PDer.ax (PAx.a3 (neg φ) (neg (neg (neg φ))))) h1
  have h3 : PDer (neg (neg φ) :: Γ) (imp (neg (neg φ)) φ) :=
    PDer.mp (PDer.ax (PAx.a3 (neg (neg φ)) φ)) h2
  exact PDer.mp h3 h0

#print axioms Describability.PAEquiv.pder_dne

-- Auxiliary lemma for φ → ¬¬φ; no separate counterpart in the paper (formalization tool).
theorem pder_dni (Γ : List Formula) (φ : Formula) : PDer Γ (imp φ (neg (neg φ))) :=
  PDer.mp (PDer.ax (PAx.a3 φ (neg (neg φ)))) (pder_dne Γ (neg φ))

#print axioms Describability.PAEquiv.pder_dni

-- Auxiliary lemma for ¬φ → (φ → ψ); no separate counterpart in the paper (formalization tool).
theorem pder_efq (Γ : List Formula) (φ ψ : Formula) : PDer Γ (imp (neg φ) (imp φ ψ)) := by
  apply pder_ded
  exact PDer.mp (PDer.ax (PAx.a3 φ ψ)) (PDer.mp (PDer.ax (PAx.a1 (neg φ) (neg ψ))) (PDer.hyp (by simp)))

#print axioms Describability.PAEquiv.pder_efq

-- Auxiliary lemma for the chain rule; no separate counterpart in the paper (formalization tool).
theorem pder_syll {Γ : List Formula} {a b c : Formula} (h1 : PDer Γ (imp a b)) (h2 : PDer Γ (imp b c)) :
    PDer Γ (imp a c) := by
  apply pder_ded
  have hs : ∀ x ∈ Γ, x ∈ a :: Γ := fun x hx => List.mem_cons_of_mem _ hx
  exact PDer.mp (pder_mono h2 hs) (PDer.mp (pder_mono h1 hs) (PDer.hyp (by simp)))

#print axioms Describability.PAEquiv.pder_syll

-- Auxiliary lemma for contraposition; no separate counterpart in the paper (formalization tool).
theorem pder_contra {Γ : List Formula} {a b : Formula} (h : PDer Γ (imp a b)) :
    PDer Γ (imp (neg b) (neg a)) :=
  PDer.mp (PDer.ax (PAx.a3 (neg b) (neg a)))
    (pder_syll (pder_dne Γ a) (pder_syll h (pder_dni Γ b)))

#print axioms Describability.PAEquiv.pder_contra

-- Auxiliary lemma for case analysis: a → φ, ¬a → φ ⊢ φ; no separate counterpart in the paper (formalization tool).
theorem pder_cases {Γ : List Formula} {a φ : Formula} (h1 : PDer Γ (imp a φ))
    (h2 : PDer Γ (imp (neg a) φ)) : PDer Γ φ := by
  have c1 := pder_contra h1
  have c2 := pder_contra h2
  have hX : PDer Γ (imp (neg φ) (neg (imp φ φ))) := by
    apply pder_ded
    have hs : ∀ x ∈ Γ, x ∈ neg φ :: Γ := fun x hx => List.mem_cons_of_mem _ hx
    have hn : PDer (neg φ :: Γ) (neg φ) := PDer.hyp (by simp)
    have ha := PDer.mp (pder_mono c1 hs) hn
    have hna := PDer.mp (pder_mono c2 hs) hn
    exact PDer.mp (PDer.mp (pder_efq _ (neg a) (neg (imp φ φ))) hna) ha
  exact PDer.mp (PDer.mp (PDer.ax (PAx.a3 (imp φ φ) φ)) hX) (pder_id Γ φ)

#print axioms Describability.PAEquiv.pder_cases

/-! ## Propositional evaluation and the Kalmár lemma -/

/-- Propositional evaluation: according to ¬ and ∧; the =, < and ∃ formulas are atoms. -/
def tv (v : Formula → Bool) : Formula → Bool
  | .eq a b => v (.eq a b)
  | .lt a b => v (.lt a b)
  | .neg φ => !tv v φ
  | .and φ ψ => tv v φ && tv v ψ
  | .ex φ => v (.ex φ)

/-- The propositional atoms of a formula. -/
def atoms : Formula → List Formula
  | .eq a b => [.eq a b]
  | .lt a b => [.lt a b]
  | .neg φ => atoms φ
  | .and φ ψ => atoms φ ++ atoms ψ
  | .ex φ => [.ex φ]

/-- Propositional tautology. -/
def Taut (φ : Formula) : Prop := ∀ v, tv v φ = true

/-- The literal of the atom a according to v. -/
def lit (v : Formula → Bool) (a : Formula) : Formula := if v a = true then a else neg a

/-- The "signed" form of the formula φ according to v. -/
def sgn (v : Formula → Bool) (φ : Formula) : Formula := if tv v φ = true then φ else neg φ

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_neg (v : Formula → Bool) (φ : Formula) : tv v (neg φ) = !tv v φ := rfl

#print axioms Describability.PAEquiv.tv_neg

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_and (v : Formula → Bool) (φ ψ : Formula) : tv v (and φ ψ) = (tv v φ && tv v ψ) :=
  rfl

#print axioms Describability.PAEquiv.tv_and

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_or (v : Formula → Bool) (φ ψ : Formula) :
    tv v (Formula.or φ ψ) = (tv v φ || tv v ψ) := by
  simp [Formula.or, tv]

#print axioms Describability.PAEquiv.tv_or

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
@[simp] theorem tv_imp (v : Formula → Bool) (φ ψ : Formula) :
    tv v (imp φ ψ) = (!tv v φ || tv v ψ) := by
  simp [imp]

#print axioms Describability.PAEquiv.tv_imp

-- Auxiliary lemma for the Kalmár lemma; no separate counterpart in the paper (formalization tool).
theorem kalmar (v : Formula → Bool) (φ : Formula) (Γ : List Formula)
    (hΓ : ∀ a ∈ atoms φ, lit v a ∈ Γ) : PDer Γ (sgn v φ) := by
  induction φ with
  | eq a b => exact PDer.hyp (hΓ (eq a b) (by simp [atoms]))
  | lt a b => exact PDer.hyp (hΓ (lt a b) (by simp [atoms]))
  | ex φ _ => exact PDer.hyp (hΓ (ex φ) (by simp [atoms]))
  | neg φ ih =>
    have h := ih (by simpa [atoms] using hΓ)
    cases hv : tv v φ
    · simp only [sgn, hv] at h
      simpa [sgn, hv] using h
    · simp only [sgn, hv] at h
      simpa [sgn, hv] using PDer.mp (pder_dni Γ φ) h
  | and φ ψ ih1 ih2 =>
    have h1 := ih1 (fun a ha => hΓ a (by simp [atoms, ha]))
    have h2 := ih2 (fun a ha => hΓ a (by simp [atoms, ha]))
    cases hv1 : tv v φ <;> cases hv2 : tv v ψ <;> simp only [sgn, hv1, hv2] at h1 h2 <;>
      simp only [sgn, tv_and, hv1, hv2, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ite_false, ite_true]
    · exact PDer.mp (pder_contra (PDer.ax (PAx.k1 φ ψ))) h1
    · exact PDer.mp (pder_contra (PDer.ax (PAx.k1 φ ψ))) h1
    · exact PDer.mp (pder_contra (PDer.ax (PAx.k2 φ ψ))) h2
    · exact PDer.mp (PDer.mp (PDer.ax (PAx.k3 φ ψ)) h1) h2

#print axioms Describability.PAEquiv.kalmar

-- Auxiliary lemma for eliminating the atoms; no separate counterpart in the paper (formalization tool).
theorem pder_elim : ∀ (L : List Formula), L.Nodup → ∀ (Γ : List Formula) (φ : Formula),
    (∀ v, PDer (L.map (lit v) ++ Γ) φ) → PDer Γ φ
  | [], _, Γ, φ, h => by simpa using h (fun _ => true)
  | a :: L, hnd, Γ, φ, h => by
    have ha : a ∉ L := (List.nodup_cons.1 hnd).1
    refine pder_elim L (List.nodup_cons.1 hnd).2 Γ φ (fun v => ?_)
    have hmap : ∀ b : Bool, L.map (lit (Function.update v a b)) = L.map (lit v) := by
      intro b
      refine List.map_congr_left (fun c hc => ?_)
      have hca : c ≠ a := fun e => ha (e ▸ hc)
      simp [lit, Function.update_of_ne hca]
    have h1 := h (Function.update v a true)
    have h0 := h (Function.update v a false)
    simp only [List.map_cons, hmap, lit, Function.update_self, ite_true, Bool.false_eq_true,
      ite_false, List.cons_append] at h1 h0
    exact pder_cases (pder_ded h1) (pder_ded h0)

#print axioms Describability.PAEquiv.pder_elim

-- Auxiliary lemma for derivability of tautologies; no separate counterpart in the paper (formalization tool).
theorem pder_taut {φ : Formula} (h : Taut φ) (Γ : List Formula) : PDer Γ φ := by
  refine pder_elim (atoms φ).dedup (List.nodup_dedup _) Γ φ (fun v => ?_)
  have := kalmar v φ ((atoms φ).dedup.map (lit v) ++ Γ) (fun a ha =>
    List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_dedup.2 ha, rfl⟩))
  simpa [sgn, h v] using this

#print axioms Describability.PAEquiv.pder_taut

/-- Implication chain: A₁ → (A₂ → … → B). -/
def impChain : List Formula → Formula → Formula
  | [], B => B
  | A :: As, B => imp A (impChain As B)

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem tv_impChain (v : Formula → Bool) (As : List Formula) (B : Formula)
    (h : (∀ A ∈ As, tv v A = true) → tv v B = true) : tv v (impChain As B) = true := by
  induction As with
  | nil => exact h (by simp)
  | cons A As ih =>
    simp only [impChain, tv_imp, Bool.or_eq_true, Bool.not_eq_true']
    cases hA : tv v A
    · exact Or.inl rfl
    · exact Or.inr (ih (fun hAs => h (fun C hC => by
        rcases List.mem_cons.1 hC with rfl | hC
        · exact hA
        · exact hAs C hC)))

#print axioms Describability.PAEquiv.tv_impChain

-- Auxiliary lemma; no separate counterpart in the paper (formalization tool).
theorem pder_impChain {Γ : List Formula} : ∀ (As : List Formula) {B : Formula},
    PDer Γ (impChain As B) → (∀ A ∈ As, PDer Γ A) → PDer Γ B
  | [], _, h, _ => h
  | A :: As, _, h, hA =>
    pder_impChain As (PDer.mp h (hA A (by simp))) (fun C hC => hA C (by simp [hC]))

#print axioms Describability.PAEquiv.pder_impChain

-- Auxiliary lemma for tautological consequence (if every evaluation that makes the elements of As
-- true also makes B true, then As ⊢ B); no separate counterpart in the paper (formalization tool).
theorem pder_tautCons {As : List Formula} {B : Formula}
    (h : ∀ v, (∀ A ∈ As, tv v A = true) → tv v B = true) : PDer As B :=
  pder_impChain As (pder_taut (fun v => tv_impChain v As B (h v)) As)
    (fun _ hA => PDer.hyp hA)

#print axioms Describability.PAEquiv.pder_tautCons

end PAEquiv

end Describability
