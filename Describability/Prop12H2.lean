import Describability.Lemma11

/-!
# Row H2 of Proposition 12 (Π₁-completeness)

H2 = {ω | for every n, if ψₙ is true, then ω(n) = 1}.

According to the table of the paper, H2 does not exclude all machines, is not effectively surely
refutable, is refutable in the limit, and is not verifiable in the limit.

* The first three statements are proved for an arbitrary primitive recursive R (in the abstract
  model of `Prop12.lean`); the second one uses Lemma 11, so there it is a hypothesis, which is
  satisfied for the concrete enumeration by `lemma11a`.
* The fourth statement uses the syntactic form of the sentences ψ_{e,x} = "φ_e(x) does not halt",
  so it is proved for the concrete enumeration (`Rpi`). Deviation from the paper: the paper refers
  to the Π⁰₂-completeness of Tot; here we prove the same by direct diagonalization (with Kleene's
  recursion theorem), because the Π⁰₂-completeness of Tot is not in Mathlib.
-/

open Set

namespace Describability.CantorSpace

variable (R : ℕ → ℕ → Bool)

/-- H2 (Π₁-completeness): for every n, if ψₙ is true, then ω(n) = 1. -/
def H2 : Set Cantor := {ω | ∀ n, n ∈ Tset R → ω n = true}

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem pref_eq_map (ω : Cantor) (L : ℕ) : pref ω L = (List.range L).map ω := by
  apply List.ext_getElem <;> simp [pref]

#print axioms Describability.CantorSpace.pref_eq_map

/-- In the paper: Proposition 12, row H2, first column: the all-1 behaviour is computable and lies
in H2. -/
theorem H2_not_excludes : ¬ ExcludesMachines (H2 R) := fun h =>
  h (fun _ => true) (fun _ _ => rfl) (Computable.const true)

#print axioms Describability.CantorSpace.H2_not_excludes

/-! ## H2 is not surely refutable -/

/-- The sequence that is 0 only at the n-th place. -/
def eN (n : ℕ) : Cantor := fun k => !decide (k = n)

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem eN_not_mem_H2_iff (n : ℕ) : eN n ∉ H2 R ↔ n ∈ Tset R := by
  simp only [H2, mem_ofPred_eq, not_forall, eN]
  constructor
  · rintro ⟨m, hm, h⟩
    have : m = n := by simpa using h
    subst this; exact hm
  · intro h; exact ⟨n, h, by simp⟩

#print axioms Describability.CantorSpace.eN_not_mem_H2_iff

/-- In the paper: Proposition 12, row H2, second column: H2 is not effectively surely refutable.
The paper's proof: from a refuting method T would be enumerable, its complement is enumerable by
Lemma 11, so T would be decidable. The first statement of Lemma 11 is a hypothesis here (`hT`). -/
theorem H2_not_effSurelyRefutable (hR : Primrec₂ R) (hT : ¬ ComputablePred (· ∈ Tset R)) :
    ¬ EffSurelyRefutable (H2 R) := by
  rintro ⟨M, hM, hiff⟩
  have hT1 : ∀ n, n ∈ Tset R ↔ ∃ L, M (pref (eN n) L) = true := fun n => by
    rw [← eN_not_mem_H2_iff]; exact hiff (eN n)
  have hex : ∀ n, ∃ k, (M (pref (eN n) k) || R n k) = true := fun n => by
    by_cases h : n ∈ Tset R
    · obtain ⟨L, hL⟩ := (hT1 n).1 h; exact ⟨L, by simp [hL]⟩
    · simp only [Tset, mem_ofPred_eq, not_forall, Bool.not_eq_false] at h
      obtain ⟨x, hx⟩ := h; exact ⟨x, by simp [hx]⟩
  have hpref : Computable₂ fun (n k : ℕ) => pref (eN n) k := by
    have : Primrec₂ fun (n k : ℕ) => (List.range k).map (eN n) :=
      Primrec.list_map (Primrec.list_range.comp Primrec.snd)
        (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd
          (Primrec.fst.comp Primrec.fst))).to₂
    exact this.to_comp.of_eq fun p => (pref_eq_map _ _).symm
  have hq : Computable₂ fun (n k : ℕ) => (M (pref (eN n) k) || R n k) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp.comp (hM.comp hpref) hR.to_comp
  have hk : Computable fun n => Nat.find (hex n) := by
    have := Partrec.rfind (p := fun n k => Part.some (M (pref (eN n) k) || R n k)) hq.partrec.to₂
    refine this.of_eq fun n => ?_
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩)
    · simpa using Nat.find_spec (hex n)
    · simpa using Nat.find_min (hex n) hm
  apply hT
  classical
  refine ⟨inferInstance, (hM.comp (hpref.comp Computable.id hk)).of_eq fun n => ?_⟩
  have hs := Nat.find_spec (hex n)
  show M (pref (eN n) (Nat.find (hex n))) = decide (n ∈ Tset R)
  cases hMv : M (pref (eN n) (Nat.find (hex n))) with
  | true => simp [(hT1 n).2 ⟨_, hMv⟩]
  | false =>
    simp only [hMv, Bool.false_or] at hs
    have : n ∉ Tset R := fun h => by rw [h _] at hs; exact Bool.noConfusion hs
    simp [this]

#print axioms Describability.CantorSpace.H2_not_effSurelyRefutable

/-! ## A general refuting method in the limit: "the least index that looks bad does not change" -/

section Gen

variable (bad : List Bool → ℕ → Bool)

/-- The least index that looks bad (`nₛ`); if there is none, the length of the slice. -/
def nbG (l : List Bool) : ℕ := (List.range l.length).findIdx (bad l)

/-- "Yes" (= ω ∉ H) if nₛ exists and nₛ = nₛ₋₁. -/
def refG (l : List Bool) : Bool :=
  decide (nbG bad l < l.length) && decide (nbG bad l = nbG bad (l.take (l.length - 1)))

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_refG (hb : Primrec₂ bad) : Primrec (refG bad) := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hnb : Primrec (nbG bad) :=
    Primrec.list_findIdx (Primrec.list_range.comp Primrec.list_length) hb
  have htake : Primrec fun l : List Bool => l.take (l.length - 1) :=
    Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)) Primrec.id
  exact hand.comp (Primrec.nat_lt.decide.comp hnb Primrec.list_length)
    (Primrec.eq.decide.comp hnb (hnb.comp htake))

#print axioms Describability.CantorSpace.primrec_refG

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem nbG_spec (l : List Bool) :
    nbG bad l ≤ l.length ∧ (∀ i < nbG bad l, bad l i = false) ∧
      (nbG bad l < l.length → bad l (nbG bad l) = true) := by
  refine ⟨?_, fun i hi => ?_, fun h => ?_⟩
  · simpa [nbG] using (List.findIdx_le_length (p := bad l) (xs := List.range l.length))
  · have hlen : i < (List.range l.length).length := by
      have := List.findIdx_le_length (p := bad l) (xs := List.range l.length)
      simp only [nbG] at hi; omega
    have := List.not_of_lt_findIdx (p := bad l) (xs := List.range l.length) hi
    rwa [List.getElem_range] at this
  · have hlen : nbG bad l < (List.range l.length).length := by simpa using h
    have := List.findIdx_getElem (p := bad l) (xs := List.range l.length) (w := hlen)
    convert this using 2
    exact (List.getElem_range _).symm

#print axioms Describability.CantorSpace.nbG_spec

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem nbG_eq (l : List Bool) {k : ℕ} (hk : k < l.length) (hlt : ∀ i < k, bad l i = false)
    (hbad : bad l k = true) : nbG bad l = k := by
  obtain ⟨hle, hbelow, hat⟩ := nbG_spec bad l
  rcases lt_trichotomy (nbG bad l) k with h | h | h
  · rw [hlt _ h] at hat
    exact absurd (hat (by omega)) (by simp)
  · exact h
  · rw [hbelow k h] at hbad
    exact absurd hbad (by simp)

#print axioms Describability.CantorSpace.nbG_eq

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem refG_pref (ω : Cantor) (L : ℕ) :
    refG bad (pref ω L) = true ↔
      nbG bad (pref ω L) < L ∧ nbG bad (pref ω L) = nbG bad (pref ω (L - 1)) := by
  simp [refG, length_pref, take_pref ω (Nat.sub_le L 1)]

#print axioms Describability.CantorSpace.refG_pref

/-- Soundness of the method: if the bad-looking status of every index is eventually constant, then
the method stabilizes on "yes" exactly when some index looks bad forever. -/
theorem refG_iff (ω : Cantor) (bω : ℕ → ℕ → Bool)
    (hpref : ∀ n L, n < L → bad (pref ω L) n = bω n L)
    (hev : ∀ n, (∃ L0, ∀ L ≥ L0, bω n L = true) ∨ (∃ L0, ∀ L ≥ L0, bω n L = false)) :
    (∃ s, ∀ t ≥ s, refG bad (pref ω t) = true) ↔ ∃ n L0, ∀ L ≥ L0, bω n L = true := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    by_contra hno
    have hconst : ∀ k, nbG bad (pref ω (s + k)) = nbG bad (pref ω s) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have := ((refG_pref bad ω (s + (k + 1))).1 (hs _ (by omega))).2
        rw [this, show s + (k + 1) - 1 = s + k by omega, ih]
    set c := nbG bad (pref ω s)
    have hcs : c < s := ((refG_pref bad ω s).1 (hs s le_rfl)).1
    obtain ⟨L0, hL0⟩ : ∃ L0, ∀ L ≥ L0, bω c L = false := by
      rcases hev c with h | h
      · exact absurd ⟨c, h⟩ hno
      · exact h
    have hk := hconst L0
    have hlt : nbG bad (pref ω (s + L0)) < (pref ω (s + L0)).length := by
      rw [hk, length_pref]; omega
    have hbad := (nbG_spec bad (pref ω (s + L0))).2.2 hlt
    rw [hk, hpref _ _ (by omega), hL0 (s + L0) (by omega)] at hbad
    exact Bool.noConfusion hbad
  · intro hex
    let nstar := Nat.find hex
    obtain ⟨Lb, hLb⟩ := Nat.find_spec hex
    have hsmall : ∀ i < nstar, ∃ L0, ∀ L ≥ L0, bω i L = false := fun i hi => by
      rcases hev i with h | h
      · exact absurd h (Nat.find_min hex hi)
      · exact h
    choose g hg using fun i : Fin nstar => hsmall i.1 i.2
    let B := (Finset.univ.sup g) + Lb + nstar + 1
    have hnb : ∀ L ≥ B, nbG bad (pref ω L) = nstar := by
      intro L hL
      have hgB : ∀ i : Fin nstar, g i ≤ L := fun i => by
        have := Finset.le_sup (f := g) (Finset.mem_univ i)
        omega
      refine nbG_eq bad _ (by rw [length_pref]; omega) (fun i hi => ?_) ?_
      · rw [hpref _ _ (by omega)]
        exact hg ⟨i, hi⟩ L (hgB ⟨i, hi⟩)
      · rw [hpref _ _ (by omega)]
        exact hLb L (by omega)
    refine ⟨B + 1, fun t ht => (refG_pref bad ω t).2 ⟨?_, ?_⟩⟩
    · rw [hnb t (by omega)]; omega
    · rw [hnb t (by omega), hnb (t - 1) (by omega)]

#print axioms Describability.CantorSpace.refG_iff

end Gen

/-! ## H2 is refutable in the limit -/

/-- For H2 an index looks bad if ω(n) = 0 and there is no counterexample to ψₙ yet. -/
def bad2 (l : List Bool) (n : ℕ) : Bool := !l.getD n false && !found R n l.length

/-- In the paper: Proposition 12, row H2, third column: H2 is refutable in the limit, by the method
described at H3, "with the second condition only". -/
theorem H2_effLimitRefutable (hR : Primrec₂ R) : EffLimitRefutable (H2 R) := by
  have hb : Primrec₂ (bad2 R) := by
    have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    have hget : Primrec₂ fun (l : List Bool) (n : ℕ) => l.getD n false :=
      (Primrec.list_getD false).comp Primrec.fst Primrec.snd
    have hfd : Primrec₂ fun (l : List Bool) (n : ℕ) => found R n l.length :=
      (primrec_found R hR).comp Primrec.snd (Primrec.list_length.comp Primrec.fst)
    exact hand.comp (Primrec.not.comp hget) (Primrec.not.comp hfd)
  refine ⟨refG (bad2 R), (primrec_refG _ hb).to_comp, fun ω => ?_⟩
  rw [refG_iff (bad2 R) ω (fun n L => !ω n && !found R n L)
    (fun n L hn => by simp [bad2, pref, List.getD_eq_getElem?_getD, hn])]
  · simp only [H2, mem_compl_iff, mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨n, hn, hω⟩
      refine ⟨n, 0, fun L _ => ?_⟩
      simp [found_false_of_mem R hn, Bool.eq_false_iff.2 hω]
    · rintro ⟨n, L0, h⟩
      have h0 := h L0 le_rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
      refine ⟨n, fun x => ?_, by simp [h0.1]⟩
      by_contra hx
      have hs : found R n (x + 1 + L0) = true := (found_iff R).2 ⟨x, by omega, by simpa using hx⟩
      have := h (x + 1 + L0) (by omega)
      simp [hs] at this
  · intro n
    cases hω : ω n
    · by_cases hT : n ∈ Tset R
      · exact Or.inl ⟨0, fun L _ => by simp [found_false_of_mem R hT]⟩
      · obtain ⟨s, hs⟩ := (not_mem_T_iff R).1 hT
        exact Or.inr ⟨s, fun L hL => by simp [found_mono R hs hL]⟩
    · exact Or.inr ⟨0, fun L _ => by simp⟩

#print axioms Describability.CantorSpace.H2_effLimitRefutable

end Describability.CantorSpace

/-! ## H2 is not verifiable in the limit either (with the concrete Π₁-enumeration) -/

namespace Describability

open Formula CantorSpace

/-- The fixed Σ₁-formula of halting (`exists_haltD`). -/
noncomputable def haltD : Formula := Classical.choose exists_haltD

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem haltD_spec : IsD0 haltD ∧ haltD.ClosedBelow 2 ∧ ∀ c : Nat.Partrec.Code,
    ((c.eval 0).Dom ↔ ∃ W, Sat (scons W (scons (Encodable.encode c) ρ₀)) haltD) :=
  Classical.choose_spec exists_haltD

#print axioms Describability.haltD_spec

/-- The core of the Π₁-sentence ψ_{e,x} = "φ_e(x) does not halt within any number s of steps":
(x̄ = x̄) ∧ ¬D(W, ⌜φ_e ∘ const x⌝). The conjunct (x̄ = x̄) only ensures that x can be bounded from
the code (x ≤ code), so that the form is syntactically recognizable. -/
noncomputable def dEX (e x : ℕ) : Formula :=
  .and (.eq (Term.numeral x) (Term.numeral x)) ((Formula.neg haltD).inst 1
    (Encodable.encode ((Denumerable.ofNat Nat.Partrec.Code e).comp (Nat.Partrec.Code.const x))))

/-- The index of ψ_{e,x} in the enumeration. -/
noncomputable def codeEX (e x : ℕ) : ℕ := enc (dEX e x)

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_codeEX : Primrec₂ codeEX := by
  have hnum : Primrec fun p : ℕ × ℕ => Term.numeral p.2 := Term.primrec_numeral.comp Primrec.snd
  have hm : Primrec fun p : ℕ × ℕ => Encodable.encode
      ((Denumerable.ofNat Nat.Partrec.Code p.1).comp (Nat.Partrec.Code.const p.2)) :=
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_comp.comp (Primrec.ofNat _ |>.comp Primrec.fst)
      (Nat.Partrec.Code.primrec_const.comp Primrec.snd))
  exact primrec_enc.comp (primrec_and.comp (primrec_eq.comp hnum hnum)
    (primrec_inst.comp hm (Primrec.const (Formula.neg haltD, 1))))

#print axioms Describability.primrec_codeEX

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Term.le_enc_numeral (x : ℕ) : x ≤ Term.enc (Term.numeral x) := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih => simp only [Term.numeral, Term.enc]; omega

#print axioms Describability.Term.le_enc_numeral

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem le_codeEX (e x : ℕ) : x ≤ codeEX e x := by
  have h1 := Term.le_enc_numeral x
  have h2 := Nat.left_le_pair (Term.enc (Term.numeral x)) (Term.enc (Term.numeral x))
  have h3 := Nat.left_le_pair (enc (Formula.eq (Term.numeral x) (Term.numeral x)))
    (enc ((Formula.neg haltD).inst 1
      (Encodable.encode ((Denumerable.ofNat Nat.Partrec.Code e).comp (Nat.Partrec.Code.const x)))))
  simp only [codeEX, dEX, enc] at h3 ⊢
  omega

#print axioms Describability.le_codeEX

/-- ψ_{e,x} is true if and only if φ_e(x) does not halt. -/
theorem codeEX_mem_T (e x : ℕ) : codeEX e x ∈ Tset Rpi ↔
    ¬ ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom := by
  obtain ⟨hD, hc, hs⟩ := haltD_spec
  set c := Denumerable.ofNat Nat.Partrec.Code e
  set m := Encodable.encode (c.comp (Nat.Partrec.Code.const x))
  have hgood : goodB (enc (dEX e x)) = true := by
    simp only [goodB, dec_enc, Bool.and_eq_true, d0b_iff, Formula.cb_iff]
    exact ⟨.and (.eq _ _) ((IsD0.neg hD).inst 1 m),
      ⟨Term.closedBelow_numeral _ _, Term.closedBelow_numeral _ _⟩, closedBelow_inst (k := 1) m hc⟩
  have hev : ((c.comp (Nat.Partrec.Code.const x)).eval 0) = c.eval x := by
    simp only [Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const]
    exact Part.bind_some x _
  rw [mem_Tset_iff, sat_psi, ← hev, hs]
  simp only [codeEX] at hgood ⊢
  simp only [delta, hgood, Bool.cond_true, dec_enc]
  simp only [dEX, sat_and, sat_eq, Term.eval_numeral, true_and, sat_inst, sat_neg, not_exists]
  have : ∀ k W, insertAt 1 k (scons W ρ₀) = scons W (scons k ρ₀) := fun k W => by
    rw [insertAt_succ_scons, insertAt_zero]
  simp only [this]
  rfl

#print axioms Describability.codeEX_mem_T

/-- The disjunction of a list of Bools is primitive recursive. -/
theorem primrec_orL : Primrec orL :=
  Primrec.list_foldr Primrec.id (Primrec.const false)
    ((Primrec.dom_bool₂ (fun a b : Bool => a || b)).comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

#print axioms Describability.primrec_orL

/-- ω_e: gives 0 exactly on the sentences of the form ψ_{e,x}, and 1 on everything else. -/
noncomputable def ωE (e : ℕ) : Cantor := fun n =>
  !orL ((List.range (n + 1)).map fun x => decide (codeEX e x = n))

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem ωE_false_iff (e n : ℕ) : ωE e n = false ↔ ∃ x, codeEX e x = n := by
  simp only [ωE, Bool.not_eq_false', orL_iff, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨x, -, h⟩; exact ⟨x, h⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, Nat.lt_succ_of_le (le_codeEX e x), rfl⟩

#print axioms Describability.ωE_false_iff

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_ωE : Primrec₂ ωE :=
  Primrec.not.comp (primrec_orL.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.eq.decide.comp (primrec_codeEX.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)).to₂))

#print axioms Describability.primrec_ωE

/-- ω_e ∈ H2 if and only if φ_e halts on every input (e ∈ Tot). -/
theorem ωE_mem_H2 (e : ℕ) : ωE e ∈ H2 Rpi ↔
    ∀ x, ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom := by
  simp only [H2, Set.mem_ofPred_eq]
  constructor
  · intro h x
    by_contra hx
    have := h _ ((codeEX_mem_T e x).2 hx)
    rw [(ωE_false_iff e _).2 ⟨x, rfl⟩] at this
    exact Bool.noConfusion this
  · intro h n hn
    cases hω : ωE e n with
    | true => rfl
    | false =>
      obtain ⟨x, rfl⟩ := (ωE_false_iff e n).1 hω
      exact absurd (h x) ((codeEX_mem_T e x).1 hn)

#print axioms Describability.ωE_mem_H2

/-- In the paper: Proposition 12, row H2, fourth column: H2 is not effectively verifiable in the
limit either. Deviation: the paper refers to the Π⁰₂-completeness of Tot. Here a direct
diagonalization: by the recursion theorem there is a program c that halts on input x if and only
if for some t > x, M says "no" on the slice ω_c↾t. Then c ∈ Tot ⇔ M does not stabilize on
"yes" on ω_c ⇔ ω_c ∉ H2 ⇔ c ∉ Tot, a contradiction. -/
theorem H2_not_effLimitVerifiable : ¬ EffLimitVerifiable (H2 Rpi) := by
  rintro ⟨M, hM, hiff⟩
  have hpref : Computable₂ fun (e t : ℕ) => pref (ωE e) t := by
    have : Primrec₂ fun (e t : ℕ) => (List.range t).map (ωE e) :=
      Primrec.list_map (Primrec.list_range.comp Primrec.snd)
        (primrec_ωE.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact this.to_comp.of_eq fun p => (pref_eq_map _ _).symm
  have hg : Computable₂ fun (a : Nat.Partrec.Code × ℕ) (t : ℕ) =>
      (decide (a.2 < t) && !M (pref (ωE (Encodable.encode a.1)) t)) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
      ((Primrec.dom_bool (fun a : Bool => !a)).to_comp.comp (hM.comp (hpref.comp
        (Computable.encode.comp (Computable.fst.comp Computable.fst)) Computable.snd)))
  have hf := Partrec.rfind (p := fun (a : Nat.Partrec.Code × ℕ) t =>
    Part.some (decide (a.2 < t) && !M (pref (ωE (Encodable.encode a.1)) t))) hg.partrec.to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ (f := fun c x => Nat.rfind fun t =>
    Part.some (decide (x < t) && !M (pref (ωE (Encodable.encode c)) t))) hf
  have hdom : ∀ x, (c.eval x).Dom ↔ ∃ t, x < t ∧ M (pref (ωE (Encodable.encode c)) t) = false := by
    intro x
    rw [hc]
    refine Nat.rfind_dom.trans ⟨?_, ?_⟩
    · rintro ⟨t, ht, -⟩
      rw [Part.mem_some_iff] at ht
      exact ⟨t, by simpa [eq_comm (a := true)] using ht⟩
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, by simp [h1, h2], fun _ => trivial⟩
  have key := hiff (ωE (Encodable.encode c))
  rw [ωE_mem_H2, Denumerable.ofNat_encode] at key
  simp only [hdom] at key
  by_cases h : ∃ s, ∀ t ≥ s, M (pref (ωE (Encodable.encode c)) t) = true
  · obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht, hft⟩ := key.2 ⟨s, hs⟩ s
    rw [hs t (by omega)] at hft
    exact Bool.noConfusion hft
  · apply h
    apply key.1
    intro x
    by_contra hx
    push Not at hx
    exact h ⟨x + 1, fun t ht => by
      cases hMt : M (pref (ωE (Encodable.encode c)) t) with
      | true => rfl
      | false => exact absurd hMt (by simp [hx t (by omega)])⟩

#print axioms Describability.H2_not_effLimitVerifiable

/-- In the paper: Proposition 12, row H2 with the concrete Π₁-enumeration, without hypotheses: H2
does not exclude all machines, is not effectively surely refutable, is refutable in the limit, and
is not verifiable in the limit. -/
theorem prop12_H2_arith :
    ¬ ExcludesMachines (H2 Rpi) ∧ ¬ EffSurelyRefutable (H2 Rpi) ∧
      EffLimitRefutable (H2 Rpi) ∧ ¬ EffLimitVerifiable (H2 Rpi) :=
  ⟨H2_not_excludes Rpi, H2_not_effSurelyRefutable Rpi primrec_Rpi lemma11a,
    H2_effLimitRefutable Rpi primrec_Rpi, H2_not_effLimitVerifiable⟩

#print axioms Describability.prop12_H2_arith

end Describability
