import Describability.MachineSide

/-!
# The hypothesis of Lucas with yes/no answers

The hypothesis {χ_TA}: "the respondent decides arithmetical truth correctly", where the n-th answer
says whether the n-th formula is a true sentence. Unlike in H5 (Proposition 13), there are no
witnesses in the answers.

**Result** (`lucas`). A computable method refutes {χ_TA} in the limit; no computable method refutes
it surely, and none verifies it in the limit. An arbitrary method refutes it surely.

Label: known. Kelly (1996), Propositions 7.13 (p. 177), 7.18 and p. 180 (after Hilbert and Bernays): refutable in the
limit by a machine and ideally refutable with certainty; Proposition 7.15, p. 178 (with Schulte): a
hypothesis {ε} with ε of finite range that a machine verifies in the limit has a recursive ε, which
excludes the other two.

**Proof idea.** χ_TA is the only sequence that satisfies Tarski's conditions. A violation of a
condition is either visible on finitely many answers, or it is of the form "∃x τ(x) was affirmed, but
every instance is denied", which is refutable once τ is fixed. So "some condition is violated" is
Σ⁰₂.
-/

namespace Describability.Lucas

open Set
open Describability.CantorSpace Describability.RandomJudge Describability.Formula

/-- On the segment l the k-th answer is v, or it has not been seen yet. -/
def at' (l : List Bool) (k : ℕ) (v : Bool) : Bool := decide (l.getD k v = v)

-- Auxiliary lemma for the hypothesis {χ_TA}; no separate counterpart in the paper (formalization tool).
theorem at'_forever (ω : Cantor) (k : ℕ) (v : Bool) :
    (∀ m, at' (pref ω m) k v = true) ↔ ω k = v := by
  simp only [at', decide_eq_true_eq]
  constructor
  · intro h
    have := h (k + 1)
    have h1 := getD_prefN ω v (Nat.lt_succ_self k)
    exact h1.symm.trans this
  · rintro rfl m
    rcases Nat.lt_or_ge k m with hk | hk
    · exact getD_prefN ω (ω k) hk
    · rw [List.getD_eq_default _ _ (by simpa [pref] using hk)]

#print axioms Describability.Lucas.at'_forever

/-- The possible violations of Tarski's conditions at the n-th formula: c = (n, a, b, m), where a, b
are the supposed answers about the parts, and m is the supposed witness. The value is "the violation
c is compatible with the segment l". -/
def viol (c : ℕ × Bool × Bool × ℕ) (l : List Bool) : Bool :=
  bif !(cb 0 (fm c.1)) then at' l c.1 true
  else sel5 (tag (fm c.1))
    (at' l c.1 (!truthA (fm c.1)))
    (at' l c.1 (!truthA (fm c.1)))
    (at' l c.1 c.2.1 && at' l (enc (c1 (fm c.1))) c.2.1)
    (at' l c.1 (!(c.2.1 && c.2.2.1)) &&
      (at' l (enc (cL (fm c.1))) c.2.1 && at' l (enc (cR (fm c.1))) c.2.2.1))
    (bif c.2.1 then at' l c.1 true &&
        (List.range l.length).all fun m => at' l (enc ((c1 (fm c.1)).inst 0 m)) false
      else at' l c.1 false && at' l (enc ((c1 (fm c.1)).inst 0 c.2.2.2)) true)

-- Auxiliary lemma for the hypothesis {χ_TA}; no separate counterpart in the paper (formalization tool).
theorem primrec_at' : Primrec fun p : List Bool × ℕ × Bool => at' p.1 p.2.1 p.2.2 := by
  have h : Primrec fun p : List Bool × ℕ × Bool => (p.1[p.2.1]?).getD p.2.2 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.eq.decide.comp h (Primrec.snd.comp Primrec.snd)).of_eq fun p => by
    simp [at', List.getD_eq_getElem?_getD]

#print axioms Describability.Lucas.primrec_at'

-- Auxiliary lemma for the hypothesis {χ_TA}; no separate counterpart in the paper (formalization tool).
theorem primrec_viol : Primrec fun p : (ℕ × Bool × Bool × ℕ) × List Bool => viol p.1 p.2 := by
  let T := (ℕ × Bool × Bool × ℕ) × List Bool
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hnot : Primrec (fun a : Bool => !a) := Primrec.dom_bool _
  have hl : Primrec fun p : T => p.2 := Primrec.snd
  have hn : Primrec fun p : T => p.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun p : T => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec fun p : T => p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hm : Primrec fun p : T => p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hφ : Primrec fun p : T => fm p.1.1 := primrec_dec.comp hn
  have hat : ∀ {k : T → ℕ} {v : T → Bool}, Primrec k → Primrec v →
      Primrec fun p : T => at' p.2 (k p) (v p) := fun hk hv =>
    primrec_at'.comp (Primrec.pair hl (Primrec.pair hk hv))
  have hcb : Primrec fun p : T => cb 0 (fm p.1.1) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair hφ (Primrec.const 0))
  have hatom := hat hn (hnot.comp (primrec_truthA.comp hφ))
  have hneg := hand.comp (hat hn ha) (hat (primrec_enc.comp (primrec_c1.comp hφ)) ha)
  have hconj := hand.comp (hat hn (hnot.comp (hand.comp ha hb)))
    (hand.comp (hat (primrec_enc.comp (primrec_cL.comp hφ)) ha)
      (hat (primrec_enc.comp (primrec_cR.comp hφ)) hb))
  have hall : Primrec fun p : T => (List.range p.2.length).all fun m =>
      at' p.2 (enc ((c1 (fm p.1.1)).inst 0 m)) false := by
    refine Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hl)) ?_
    exact primrec_at'.comp (Primrec.pair (hl.comp Primrec.fst) (Primrec.pair
      (primrec_enc.comp (primrec_inst.comp Primrec.snd (Primrec.pair
        (primrec_c1.comp (hφ.comp Primrec.fst)) (Primrec.const 0)))) (Primrec.const false)))
  have hex := Primrec.cond ha (hand.comp (hat hn (Primrec.const true)) hall)
    (hand.comp (hat hn (Primrec.const false)) (hat (primrec_enc.comp (primrec_inst.comp hm
      (Primrec.pair (primrec_c1.comp hφ) (Primrec.const 0)))) (Primrec.const true)))
  exact Primrec.cond (hnot.comp hcb) (hat hn (Primrec.const true))
    (primrec_sel5 (primrec_tag.comp hφ) hatom hatom hneg hconj hex)

#print axioms Describability.Lucas.primrec_viol

-- Auxiliary lemma for the hypothesis {χ_TA}; no separate counterpart in the paper (formalization tool).
theorem and_forever {p q : ℕ → Bool} : (∀ m, (p m && q m) = true) ↔
    (∀ m, p m = true) ∧ ∀ m, q m = true := by
  simp only [Bool.and_eq_true, forall_and]

#print axioms Describability.Lucas.and_forever

-- Auxiliary lemma for the hypothesis {χ_TA}; no separate counterpart in the paper (formalization tool).
/-- What each kind of violation says about the whole sequence ω, for a closed formula. -/
theorem viol_forever (ω : Cantor) (a b : Bool) (k : ℕ) :
    (∀ s t, (Formula.eq s t).ClosedBelow 0 →
      ((∀ m, viol (enc (.eq s t), a, b, k) (pref ω m) = true) ↔
        ω (enc (.eq s t)) = !decide (s.evalZ = t.evalZ))) ∧
    (∀ s t, (Formula.lt s t).ClosedBelow 0 →
      ((∀ m, viol (enc (.lt s t), a, b, k) (pref ω m) = true) ↔
        ω (enc (.lt s t)) = !decide (s.evalZ < t.evalZ))) ∧
    (∀ φ : Formula, (Formula.neg φ).ClosedBelow 0 →
      ((∀ m, viol (enc (.neg φ), a, b, k) (pref ω m) = true) ↔
        ω (enc (.neg φ)) = a ∧ ω (enc φ) = a)) ∧
    (∀ φ ψ : Formula, (Formula.and φ ψ).ClosedBelow 0 →
      ((∀ m, viol (enc (.and φ ψ), a, b, k) (pref ω m) = true) ↔
        ω (enc (.and φ ψ)) = !(a && b) ∧ ω (enc φ) = a ∧ ω (enc ψ) = b)) ∧
    ∀ τ : Formula, (Formula.ex τ).ClosedBelow 0 →
      ((∀ m, viol (enc (.ex τ), a, b, k) (pref ω m) = true) ↔
        (a = true ∧ ω (enc (.ex τ)) = true ∧ ∀ j, ω (enc (τ.inst 0 j)) = false) ∨
        (a = false ∧ ω (enc (.ex τ)) = false ∧ ω (enc (τ.inst 0 k)) = true)) := by
  refine ⟨fun s t h => ?_, fun s t h => ?_, fun φ h => ?_, fun φ ψ h => ?_, fun τ h => ?_⟩
  · have : ∀ l, viol (enc (.eq s t), a, b, k) l =
        at' l (enc (.eq s t)) (!decide (s.evalZ = t.evalZ)) := fun l => by
      simp [viol, dec_enc, (cb_iff 0 _).2 h, truthA]
    simp only [this, at'_forever]
  · have : ∀ l, viol (enc (.lt s t), a, b, k) l =
        at' l (enc (.lt s t)) (!decide (s.evalZ < t.evalZ)) := fun l => by
      simp [viol, dec_enc, (cb_iff 0 _).2 h, truthA]
    simp only [this, at'_forever]
  · have : ∀ l, viol (enc (.neg φ), a, b, k) l =
        (at' l (enc (.neg φ)) a && at' l (enc φ) a) := fun l => by
      simp [viol, dec_enc, (cb_iff 0 _).2 h]
    simp only [this, and_forever, at'_forever]
  · have : ∀ l, viol (enc (.and φ ψ), a, b, k) l =
        (at' l (enc (.and φ ψ)) (!(a && b)) && (at' l (enc φ) a && at' l (enc ψ) b)) := fun l => by
      simp [viol, dec_enc, (cb_iff 0 _).2 h]
    simp only [this, and_forever, at'_forever]
  · have : ∀ l, viol (enc (.ex τ), a, b, k) l =
        (bif a then at' l (enc (.ex τ)) true &&
          (List.range l.length).all fun m => at' l (enc (τ.inst 0 m)) false
        else at' l (enc (.ex τ)) false && at' l (enc (τ.inst 0 k)) true) := fun l => by
      simp [viol, dec_enc, (cb_iff 0 _).2 h]
    simp only [this]
    cases a
    · simp only [Bool.cond_false, and_forever, at'_forever]
      simp
    · simp only [Bool.cond_true, and_forever, at'_forever]
      simp only [true_and, Bool.true_eq_false, false_and, or_false]
      refine and_congr_right fun _ => ⟨fun H j => ?_, fun H m => ?_⟩
      · have h1 := H (enc (τ.inst 0 j) + j + 1)
        rw [List.all_eq_true] at h1
        have h2 := h1 j (by simp only [List.mem_range, pref, List.length_ofFn]; omega)
        simp only [at', decide_eq_true_eq] at h2
        exact (getD_prefN ω false (by omega)).symm.trans h2
      · rw [List.all_eq_true]
        exact fun j _ => (at'_forever ω _ _).2 (H j) m

#print axioms Describability.Lucas.viol_forever

/-- Of the sequences of yes/no answers, exactly χ_TA satisfies Tarski's conditions: every other
sequence has a violation compatible with all of its initial segments. -/
theorem ne_chiTA_iff (ω : Cantor) :
    ω ≠ chiTA ↔ ∃ c, ∀ m, viol c (pref ω m) = true := by
  classical
  have hopen : ∀ n a b k, ¬ (fm n).ClosedBelow 0 →
      ((∀ m, viol (n, a, b, k) (pref ω m) = true) ↔ ω n = true) := by
    intro n a b k hn
    have h1 : cb 0 (fm n) = false := by rw [← Bool.not_eq_true, cb_iff]; exact hn
    have : ∀ l, viol (n, a, b, k) l = at' l n true := fun l => by simp [viol, h1]
    simp only [this, at'_forever]
  constructor
  · intro hne
    by_contra hno
    have hno : ∀ c, ¬ ∀ m, viol c (pref ω m) = true := fun c h => hno ⟨c, h⟩
    have hV := fun a b k => viol_forever ω a b k
    -- complete ω with least witnesses to a member of H5
    let W : ℕ → ℕ := fun n =>
      if h : (tag (fm n) = 4 ∧ ω n = true) ∧ ∃ m, ω (enc ((c1 (fm n)).inst 0 m)) = true
      then Nat.find h.2 else 0
    let y : ℕ → Bool × ℕ := fun n => (ω n, W n)
    have hex1 : ∀ τ : Formula, (Formula.ex τ).ClosedBelow 0 → ω (enc (.ex τ)) = true →
        ∃ m, ω (enc (τ.inst 0 m)) = true := by
      intro τ hτ ht
      by_contra hall
      push Not at hall
      exact hno _ (((hV true false 0).2.2.2.2 τ hτ).2
        (Or.inl ⟨rfl, ht, fun j => by simpa using hall j⟩))
    have hex0 : ∀ τ : Formula, (Formula.ex τ).ClosedBelow 0 → ω (enc (.ex τ)) = false →
        ∀ m, ω (enc (τ.inst 0 m)) = false := by
      intro τ hτ ht m
      by_contra hm
      exact hno _ (((hV false false m).2.2.2.2 τ hτ).2 (Or.inr ⟨rfl, ht, by simpa using hm⟩))
    have hy : y ∈ H5N := by
      refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h2 : ω n = false := by
          by_contra ht
          exact hno _ ((hopen n false false 0 hn).2 (by simpa using ht))
        simp [y, W, h2]
      · rintro ⟨φ, hc⟩ hat
        show ω (enc φ) = true ↔ Formula.Sat ρ₀ φ
        cases φ with
        | eq s t =>
          have h1 := mt ((hV false false 0).1 s t hc).2 (hno _)
          rw [Bool.not_eq_not] at h1
          rw [h1]
          exact (decide_iff_self _).symm
        | lt s t =>
          have h1 := mt ((hV false false 0).2.1 s t hc).2 (hno _)
          rw [Bool.not_eq_not] at h1
          rw [h1]
          exact (decide_iff_self _).symm
        | neg _ => exact hat.elim
        | and _ _ => exact hat.elim
        | ex _ => exact hat.elim
      · intro φ hc
        show ω (enc (.neg φ)) = !ω (enc φ)
        have h1 := mt ((hV (ω (enc φ)) false 0).2.2.1 φ hc).2 (hno _)
        have h2 : ω (enc (.neg φ)) ≠ ω (enc φ) := fun h => h1 ⟨h, rfl⟩
        exact Bool.eq_not_of_ne h2
      · intro φ ψ hc
        show ω (enc (.and φ ψ)) = (ω (enc φ) && ω (enc ψ))
        have h1 := mt ((hV (ω (enc φ)) (ω (enc ψ)) 0).2.2.2.1 φ ψ hc).2 (hno _)
        have h2 : ω (enc (.and φ ψ)) ≠ !(ω (enc φ) && ω (enc ψ)) := fun h => h1 ⟨h, rfl, rfl⟩
        exact Bool.not_eq_not.1 h2
      · intro τ hc ht
        change ω (enc (.ex τ)) = true at ht
        have hW : W (enc (.ex τ)) = Nat.find (hex1 τ hc ht) := by
          simp only [W, fm, dec_enc, tag_ex, c1_ex, ht, and_self, true_and]
          rw [dite_eq_left (hex1 τ hc ht)]
        show ω (enc (τ.inst 0 (W (enc (.ex τ))))) = true ∧
          ∀ m < W (enc (.ex τ)), ω (enc (τ.inst 0 m)) = false
        rw [hW]
        exact ⟨Nat.find_spec (hex1 τ hc ht), fun m hm => by
          simpa using Nat.find_min (hex1 τ hc ht) hm⟩
      · intro τ hc hf
        exact hex0 τ hc hf
      · rintro ⟨φ, hc⟩ hσ
        show W (enc φ) = 0
        have hneg : ¬ (tag φ = 4 ∧ ω (enc φ) = true) := by
          rintro ⟨h1, h2⟩
          rcases hσ with hσ | hσ
          · cases φ with
            | ex _ => exact hσ trivial
            | _ => simp at h1
          · change ω (enc φ) = false at hσ
            rw [h2] at hσ; exact Bool.noConfusion hσ
        simp only [W, fm, dec_enc]
        rw [dite_eq_right fun h => hneg h.1]
    exact hne (funext fun n => fst_of_mem hy n)
  · rintro ⟨⟨n, a, b, k⟩, hc⟩ rfl
    obtain ⟨φ, rfl⟩ : ∃ φ, n = enc φ := ⟨fm n, (enc_dec n).symm⟩
    have hV := viol_forever chiTA a b k
    by_cases hcl : φ.ClosedBelow 0
    swap
    · have h1 := (hopen _ a b k (by simpa [fm, dec_enc] using hcl)).1 hc
      simp [chiTA, fm, dec_enc, hcl] at h1
    cases φ with
    | eq s t =>
      have h1 := (hV.1 s t hcl).1 hc
      have h2 := chiTA_enc hcl
      rw [h1] at h2
      simp only [Formula.Sat, Term.evalZ] at h2
      by_cases hh : s.eval ρ₀ = t.eval ρ₀ <;> simp [hh] at h2
    | lt s t =>
      have h1 := (hV.2.1 s t hcl).1 hc
      have h2 := chiTA_enc hcl
      rw [h1] at h2
      simp only [Formula.Sat, Term.evalZ] at h2
      by_cases hh : s.eval ρ₀ < t.eval ρ₀ <;> simp [hh] at h2
    | neg φ =>
      obtain ⟨h1, h2⟩ := (hV.2.2.1 φ hcl).1 hc
      have h3 := chiTA_enc hcl
      have h4 := chiTA_enc (φ := φ) hcl
      rw [h1] at h3; rw [h2] at h4
      simp only [Formula.Sat] at h3
      exact iff_not_self (h4.symm.trans h3)
    | and φ ψ =>
      obtain ⟨h1, h2, h3⟩ := (hV.2.2.2.1 φ ψ hcl).1 hc
      have h4 := chiTA_enc hcl
      have h5 := chiTA_enc (φ := φ) hcl.1
      have h6 := chiTA_enc (φ := ψ) hcl.2
      rw [h1] at h4; rw [h2] at h5; rw [h3] at h6
      simp only [Formula.Sat] at h4
      rw [← h5, ← h6] at h4
      cases a <;> cases b <;> simp at h4
    | ex τ =>
      have hs : ∀ m, chiTA (enc (τ.inst 0 m)) = true ↔ Formula.Sat (scons m ρ₀) τ := fun m => by
        rw [chiTA_enc (closedBelow_inst m hcl), sat_inst, insertAt_zero]
      have h4 := chiTA_enc hcl
      simp only [Formula.Sat] at h4
      rcases (hV.2.2.2.2 τ hcl).1 hc with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · obtain ⟨m, hm⟩ := h4.1 h1
        have := (hs m).2 hm
        rw [h2 m] at this; exact Bool.noConfusion this
      · have := h4.2 ⟨k, (hs k).1 h2⟩
        rw [h1] at this; exact Bool.noConfusion this

#print axioms Describability.Lucas.ne_chiTA_iff

/-- A computable method refutes in the limit the hypothesis "the respondent decides arithmetical
truth correctly".

Label: known (Kelly 1996, Proposition 7.18 and p. 180). -/
theorem chiTA_effLimitRefutable : EffLimitRefutable ({chiTA} : Set Cantor) := by
  let dc : ℕ → ℕ × Bool × Bool × ℕ := fun i => (Encodable.decode i).getD (0, false, false, 0)
  have hdc : Primrec dc := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  refine ⟨sigmaM fun i l => viol (dc i) l,
    (computable_sigmaM (β := Unit) (R := fun _ i l => viol (dc i) l) ?_).comp
        (Computable.const ()) Computable.id, fun ω => ?_⟩
  · exact (primrec_viol.comp (Primrec.pair (hdc.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).to_comp
  · rw [mem_compl_iff, mem_singleton_iff, ← ne_eq, ne_chiTA_iff]
    refine Iff.trans ?_ (sigmaM_spec _ ω).symm
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨Encodable.encode c, fun m => ?_⟩
      have : dc (Encodable.encode c) = c := by
        show (Encodable.decode (Encodable.encode c)).getD _ = c
        rw [Encodable.encodek]; rfl
      rw [this]; exact hc m
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩

#print axioms Describability.Lucas.chiTA_effLimitRefutable

/-- The hypothesis of Lucas with yes/no answers, {χ_TA}: a computable method refutes it in the
limit; no computable method refutes it surely; no computable method verifies it in the limit; some
(not computable) method refutes it surely.

Label: known (Kelly 1996, Propositions 7.13, 7.15 and 7.18, pp. 177-180). The second and the third
part are the case χ = χ_TA of `cor10_singleton`. -/
theorem lucas : EffLimitRefutable ({chiTA} : Set Cantor) ∧
    ¬ EffSurelyRefutable ({chiTA} : Set Cantor) ∧
    ¬ EffLimitVerifiable ({chiTA} : Set Cantor) ∧
    SurelyVerifiable ({chiTA}ᶜ : Set Cantor) :=
  ⟨chiTA_effLimitRefutable, (cor10_singleton _ chiTA_not_computable).2,
    (cor10_singleton _ chiTA_not_computable).1,
    (surelyVerifiable_iff_isOpen _).2 isOpen_compl_singleton⟩

#print axioms Describability.Lucas.lucas

end Describability.Lucas
