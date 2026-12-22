import Describability.Thm9

/-!
# Rows H1 and H3 of Proposition 12

In the paper ψ₀, ψ₁, … is a computable enumeration of the Π₁-sentences, and T is the set of indices
of the true Π₁-sentences. A Π₁-sentence has the form ∀x φ(x), where φ is a bounded (Δ₀) formula, so
the relation "x is a counterexample to ψₙ" is primitive recursive.

Formalization (abstract model): we are given a primitive recursive `R : ℕ → ℕ → Bool`
("x is a counterexample to the sentence ψₙ"), and `T = {n | ∀ x, R n x = false}`. This captures
exactly the structure of the Π₁-sentences; the proof does not refer to the concrete arithmetical
syntax.

In this file the first claim of Lemma 11 (T is not decidable) is a hypothesis (`hT`), because the
results here are stated for an arbitrary R. The second claim of Lemma 11 (the false ones are
enumerable) is automatic in the model.

The unconditional forms are elsewhere: `Lemma11.lean` gives the concrete R (the enumeration of the
Π₁-sentences in the language of arithmetic) and proves Lemma 11 for it, so rows H1 and H3 also
hold unconditionally (`prop12_H1_arith`, `prop12_H3_arith`). Row H2 is in the file
`Prop12H2.lean`, row H4 in the file `Prop12H4.lean`; the identity H3 = H1 ∩ H2 and the
topological remark after Proposition 12 are in the file `Remarks.lean`.
-/

open Set

namespace Describability.CantorSpace

variable (R : ℕ → ℕ → Bool)

/-- The indices of the true Π₁-sentences: those `n` for which ψₙ has no counterexample. -/
def Tset : Set ℕ := {n | ∀ x, R n x = false}

/-- H1 (Π₁-soundness): for every n, if ω(n) = 1, then ψₙ is true. -/
def H1 : Set Cantor := {ω | ∀ n, ω n = true → n ∈ Tset R}

open Classical in
/-- χ_T, the characteristic sequence of the set T. -/
noncomputable def chiT : Cantor := fun n => decide (n ∈ Tset R)

/-- H3 (Π₁-truth): H3 = {χ_T}. -/
noncomputable def H3 : Set Cantor := {chiT R}

/-- Effectively refutable in the limit: its complement is effectively verifiable in the limit. -/
def EffLimitRefutable (H : Set Cantor) : Prop := EffLimitVerifiable Hᶜ

/-! ## Counterexample search -/

/-- Whether there is a counterexample to ψₙ below `s`. -/
def found (n s : ℕ) : Bool := (List.range s).any (R n)

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem found_iff {n s : ℕ} : found R n s = true ↔ ∃ x < s, R n x = true := by
  simp [found]

#print axioms Describability.CantorSpace.found_iff

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem found_mono {n s s' : ℕ} (h : found R n s = true) (hs : s ≤ s') : found R n s' = true := by
  obtain ⟨x, hx, hR⟩ := (found_iff R).1 h
  exact (found_iff R).2 ⟨x, by omega, hR⟩

#print axioms Describability.CantorSpace.found_mono

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem not_mem_T_iff {n : ℕ} : n ∉ Tset R ↔ ∃ s, found R n s = true := by
  simp only [Tset, mem_ofPred_eq, not_forall, Bool.not_eq_false, found_iff]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x + 1, x, by omega, hx⟩
  · rintro ⟨s, x, -, hx⟩; exact ⟨x, hx⟩

#print axioms Describability.CantorSpace.not_mem_T_iff

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem found_false_of_mem {n : ℕ} (h : n ∈ Tset R) (s : ℕ) : found R n s = false := by
  cases hf : found R n s
  · rfl
  · exact absurd ⟨s, hf⟩ ((not_mem_T_iff R).not.1 (not_not.2 h))

#print axioms Describability.CantorSpace.found_false_of_mem

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_found (hR : Primrec₂ R) : Primrec₂ (found R) :=
  Primrec.list_any (Primrec.list_range.comp Primrec.snd) (hR.comp (Primrec.fst.comp Primrec.fst)
    Primrec.snd)

#print axioms Describability.CantorSpace.primrec_found

/-! ## H1 -/

/-- The refuting method of H1: whether on the observed initial segment there is an asserted ψₙ
for which we have already found a counterexample. -/
def refH1 (l : List Bool) : Bool :=
  (List.range l.length).any fun n => l.getD n false && found R n l.length

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem refH1_pref_iff (ω : Cantor) (L : ℕ) :
    refH1 R (pref ω L) = true ↔ ∃ n < L, ω n = true ∧ found R n L = true := by
  simp only [refH1, List.any_eq_true, List.mem_range, length_pref, Bool.and_eq_true]
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨n, hn, by rwa [getD_pref' ω hn] at h1, h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨n, hn, by rwa [getD_pref' ω hn], h2⟩
where
  getD_pref' (ω : Cantor) {n L : ℕ} (hn : n < L) : (pref ω L).getD n false = ω n := by
    simp [pref, List.getD_eq_getElem?_getD, hn]

#print axioms Describability.CantorSpace.refH1_pref_iff

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem refH1_mono (ω : Cantor) {L L' : ℕ} (h : refH1 R (pref ω L) = true) (hL : L ≤ L') :
    refH1 R (pref ω L') = true := by
  obtain ⟨n, hn, h1, h2⟩ := (refH1_pref_iff R ω L).1 h
  exact (refH1_pref_iff R ω L').2 ⟨n, by omega, h1, found_mono R h2 hL⟩

#print axioms Describability.CantorSpace.refH1_mono

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem not_mem_H1_iff (ω : Cantor) : ω ∉ H1 R ↔ ∃ L, refH1 R (pref ω L) = true := by
  simp only [H1, mem_ofPred_eq, not_forall, refH1_pref_iff]
  constructor
  · rintro ⟨n, hn, hT⟩
    obtain ⟨s, hs⟩ := (not_mem_T_iff R).1 hT
    exact ⟨max s (n + 1), n, by omega, hn, found_mono R hs (le_max_left _ _)⟩
  · rintro ⟨L, n, -, hn, hf⟩
    exact ⟨n, hn, (not_mem_T_iff R).2 ⟨L, hf⟩⟩

#print axioms Describability.CantorSpace.not_mem_H1_iff

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_refH1 (hR : Primrec₂ R) : Primrec (refH1 R) := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  refine Primrec.list_any (Primrec.list_range.comp Primrec.list_length) ?_
  exact hand.comp ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)
    ((primrec_found R hR).comp Primrec.snd (Primrec.list_length.comp Primrec.fst))

#print axioms Describability.CantorSpace.primrec_refH1

/-- In the paper: Proposition 12, row H1: H1 does not exclude every machine, is effectively
surely refutable, refutable in the limit and verifiable in the limit. -/
theorem prop12_H1 (hR : Primrec₂ R) :
    ¬ ExcludesMachines (H1 R) ∧ EffSurelyRefutable (H1 R) ∧ EffLimitRefutable (H1 R) ∧
      EffLimitVerifiable (H1 R) := by
  have hM := (primrec_refH1 R hR).to_comp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the all-0 behaviour is computable and lies in H1
    intro h
    exact h (fun _ => false) (fun n hn => by simp at hn) (Computable.const false)
  · exact ⟨refH1 R, hM, fun ω => not_mem_H1_iff R ω⟩
  · refine ⟨refH1 R, hM, fun ω => ?_⟩
    rw [mem_compl_iff, not_mem_H1_iff]
    constructor
    · rintro ⟨L, hL⟩
      exact ⟨L, fun t ht => refH1_mono R ω hL ht⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, hs s le_rfl⟩
  · refine ⟨fun l => !refH1 R l, (Primrec.dom_bool _).to_comp.comp hM, fun ω => ?_⟩
    constructor
    · intro hω
      refine ⟨0, fun t _ => ?_⟩
      dsimp only
      cases h : refH1 R (pref ω t)
      · rfl
      · exact absurd ((not_mem_H1_iff R ω).2 ⟨t, h⟩) (not_not.2 hω)
    · rintro ⟨s, hs⟩
      by_contra hω
      obtain ⟨L, hL⟩ := (not_mem_H1_iff R ω).1 hω
      have := hs (max s L) (le_max_left _ _)
      dsimp only at this
      rw [refH1_mono R ω hL (le_max_right _ _)] at this
      exact Bool.noConfusion this

#print axioms Describability.CantorSpace.prop12_H1

/-! ## H3 -/

/-- The index `n` "looks bad" on the segment `l` (after s = |l| steps): it asserts ψₙ but there
is already a counterexample, or it does not assert it and there is no counterexample yet. -/
def bad (l : List Bool) (n : ℕ) : Bool :=
  (l.getD n false && found R n l.length) || (!l.getD n false && !found R n l.length)

/-- The least index that looks bad (`nₛ`); if there is none, the length of the segment. -/
def nb (l : List Bool) : ℕ := (List.range l.length).findIdx (bad R l)

/-- The refuting-in-the-limit method of H3: "yes" (= ω ∉ H3) if nₛ exists and nₛ = nₛ₋₁. -/
def refH3 (l : List Bool) : Bool :=
  decide (nb R l < l.length) && decide (nb R l = nb R (l.take (l.length - 1)))

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_refH3 (hR : Primrec₂ R) : Primrec (refH3 R) := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
  have hnot : Primrec (fun a : Bool => !a) := Primrec.dom_bool _
  have hget : Primrec₂ fun (l : List Bool) (n : ℕ) => l.getD n false :=
    (Primrec.list_getD false).comp Primrec.fst Primrec.snd
  have hfd : Primrec₂ fun (l : List Bool) (n : ℕ) => found R n l.length :=
    (primrec_found R hR).comp Primrec.snd (Primrec.list_length.comp Primrec.fst)
  have hbad : Primrec₂ (bad R) :=
    hor.comp (hand.comp hget hfd) (hand.comp (hnot.comp hget) (hnot.comp hfd))
  have hnb : Primrec (nb R) := Primrec.list_findIdx (Primrec.list_range.comp Primrec.list_length) hbad
  have htake : Primrec fun l : List Bool => l.take (l.length - 1) :=
    Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)) Primrec.id
  exact hand.comp (Primrec.nat_lt.decide.comp hnb Primrec.list_length)
    (Primrec.eq.decide.comp hnb (hnb.comp htake))

#print axioms Describability.CantorSpace.primrec_refH3

/-- The bad-index expression on an initial segment of a sequence. -/
def badω (ω : Cantor) (n L : ℕ) : Bool :=
  (ω n && found R n L) || (!ω n && !found R n L)

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem bad_pref (ω : Cantor) {n L : ℕ} (hn : n < L) : bad R (pref ω L) n = badω R ω n L := by
  simp [bad, badω, pref, List.getD_eq_getElem?_getD, hn]

#print axioms Describability.CantorSpace.bad_pref

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem nb_spec (l : List Bool) :
    nb R l ≤ l.length ∧ (∀ i < nb R l, bad R l i = false) ∧
      (nb R l < l.length → bad R l (nb R l) = true) := by
  refine ⟨?_, fun i hi => ?_, fun h => ?_⟩
  · simpa [nb] using (List.findIdx_le_length (p := bad R l) (xs := List.range l.length))
  · have hlen : i < (List.range l.length).length := by
      have := List.findIdx_le_length (p := bad R l) (xs := List.range l.length)
      simp only [nb] at hi; omega
    have := List.not_of_lt_findIdx (p := bad R l) (xs := List.range l.length) hi
    rwa [List.getElem_range] at this
  · have hlen : nb R l < (List.range l.length).length := by simpa using h
    have := List.findIdx_getElem (p := bad R l) (xs := List.range l.length) (w := hlen)
    convert this using 2
    exact (List.getElem_range _).symm

#print axioms Describability.CantorSpace.nb_spec

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem nb_eq (l : List Bool) {k : ℕ} (hk : k < l.length) (hlt : ∀ i < k, bad R l i = false)
    (hbad : bad R l k = true) : nb R l = k := by
  obtain ⟨hle, hbelow, hat⟩ := nb_spec R l
  rcases lt_trichotomy (nb R l) k with h | h | h
  · rw [hlt _ h] at hat
    exact absurd (hat (by omega)) (by simp)
  · exact h
  · rw [hbelow k h] at hbad
    exact absurd hbad (by simp)

#print axioms Describability.CantorSpace.nb_eq

/-- An index answered correctly looks good forever after some time. -/
theorem eventually_good (ω : Cantor) {n : ℕ} (hn : ω n = chiT R n) :
    ∃ L0, ∀ L ≥ L0, badω R ω n L = false := by
  classical
  by_cases hT : n ∈ Tset R
  · have hω : ω n = true := by rw [hn]; simp [chiT, hT]
    exact ⟨0, fun L _ => by simp [badω, hω, found_false_of_mem R hT]⟩
  · have hω : ω n = false := by rw [hn]; simp [chiT, hT]
    obtain ⟨s, hs⟩ := (not_mem_T_iff R).1 hT
    exact ⟨s, fun L hL => by simp [badω, hω, found_mono R hs hL]⟩

#print axioms Describability.CantorSpace.eventually_good

/-- An index answered incorrectly looks bad forever after some time. -/
theorem eventually_bad (ω : Cantor) {n : ℕ} (hn : ω n ≠ chiT R n) :
    ∃ L0, ∀ L ≥ L0, badω R ω n L = true := by
  classical
  by_cases hT : n ∈ Tset R
  · have hω : ω n = false := by
      have : chiT R n = true := by simp [chiT, hT]
      cases h : ω n <;> simp_all
    exact ⟨0, fun L _ => by simp [badω, hω, found_false_of_mem R hT]⟩
  · have hω : ω n = true := by
      have : chiT R n = false := by simp [chiT, hT]
      cases h : ω n <;> simp_all
    obtain ⟨s, hs⟩ := (not_mem_T_iff R).1 hT
    exact ⟨s, fun L hL => by simp [badω, hω, found_mono R hs hL]⟩

#print axioms Describability.CantorSpace.eventually_bad

-- Auxiliary lemma for rows H1 and H3 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem refH3_pref (ω : Cantor) (L : ℕ) :
    refH3 R (pref ω L) = true ↔ nb R (pref ω L) < L ∧ nb R (pref ω L) = nb R (pref ω (L - 1)) := by
  simp [refH3, length_pref, take_pref ω (Nat.sub_le L 1)]

#print axioms Describability.CantorSpace.refH3_pref

/-- If ω ≠ χ_T, then after some time the method says "yes" forever (ω ∉ H3). -/
theorem refH3_of_ne (ω : Cantor) (hω : ω ≠ chiT R) :
    ∃ s, ∀ t ≥ s, refH3 R (pref ω t) = true := by
  classical
  have hex : ∃ n, ω n ≠ chiT R n := by
    by_contra h
    push Not at h
    exact hω (funext h)
  let nstar := Nat.find hex
  have hstar : ω nstar ≠ chiT R nstar := Nat.find_spec hex
  have hsmall : ∀ i < nstar, ω i = chiT R i := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  choose g hg using fun i : Fin nstar => eventually_good R ω (hsmall i.1 i.2)
  obtain ⟨Lb, hLb⟩ := eventually_bad R ω hstar
  let B := (Finset.univ.sup g) + Lb + nstar + 1
  -- from B on, the least bad index is nstar
  have hnb : ∀ L ≥ B, nb R (pref ω L) = nstar := by
    intro L hL
    have hgB : ∀ i : Fin nstar, g i ≤ L := fun i => by
      have := Finset.le_sup (f := g) (Finset.mem_univ i)
      omega
    refine nb_eq R _ (by rw [length_pref]; omega) (fun i hi => ?_) ?_
    · rw [bad_pref R ω (by omega)]
      exact hg ⟨i, hi⟩ L (hgB ⟨i, hi⟩)
    · rw [bad_pref R ω (by omega)]
      exact hLb L (by omega)
  refine ⟨B + 1, fun t ht => (refH3_pref R ω t).2 ⟨?_, ?_⟩⟩
  · rw [hnb t (by omega)]; omega
  · rw [hnb t (by omega), hnb (t - 1) (by omega)]

#print axioms Describability.CantorSpace.refH3_of_ne

/-- If ω = χ_T, then the method does not settle on "yes" for good. -/
theorem not_refH3_chiT : ¬ ∃ s, ∀ t ≥ s, refH3 R (pref (chiT R) t) = true := by
  rintro ⟨s, hs⟩
  set ω := chiT R
  -- nₜ = n_s for every t ≥ s
  have hconst : ∀ k, nb R (pref ω (s + k)) = nb R (pref ω s) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have := ((refH3_pref R ω (s + (k + 1))).1 (hs _ (by omega))).2
      rw [this, show s + (k + 1) - 1 = s + k by omega, ih]
  set c := nb R (pref ω s)
  have hcs : c < s := ((refH3_pref R ω s).1 (hs s le_rfl)).1
  obtain ⟨L0, hL0⟩ := eventually_good R ω (n := c) rfl
  have hk := hconst L0
  have hlt : nb R (pref ω (s + L0)) < (pref ω (s + L0)).length := by
    rw [hk, length_pref]; omega
  have hbad := (nb_spec R (pref ω (s + L0))).2.2 hlt
  rw [hk, bad_pref R ω (by omega), hL0 (s + L0) (by omega)] at hbad
  exact Bool.noConfusion hbad

#print axioms Describability.CantorSpace.not_refH3_chiT

/-- χ_T is not computable if T is not decidable (the proof of Proposition 12, H3: "χ_T is not
computable (Lemma 11)"). -/
theorem chiT_not_computable (hT : ¬ ComputablePred (· ∈ Tset R)) : ¬ Computable (chiT R) := by
  classical
  intro h
  exact hT ⟨fun n => Classical.propDecidable _, h⟩

#print axioms Describability.CantorSpace.chiT_not_computable

/-- In the paper: Proposition 12, row H3: H3 excludes every machine, is not effectively surely
refutable, is refutable in the limit, and is not verifiable in the limit. The first claim of
Lemma 11 (T is not decidable) is used as a hypothesis. -/
theorem prop12_H3 (hR : Primrec₂ R) (hT : ¬ ComputablePred (· ∈ Tset R)) :
    ExcludesMachines (H3 R) ∧ ¬ EffSurelyRefutable (H3 R) ∧ EffLimitRefutable (H3 R) ∧
      ¬ EffLimitVerifiable (H3 R) := by
  have hχ := chiT_not_computable R hT
  obtain ⟨hlim, href⟩ := cor10_singleton (chiT R) hχ
  refine ⟨fun ω hω => by rw [mem_singleton_iff.1 hω]; exact hχ, href, ?_, hlim⟩
  refine ⟨refH3 R, (primrec_refH3 R hR).to_comp, fun ω => ?_⟩
  simp only [H3, mem_compl_iff, mem_singleton_iff]
  constructor
  · exact refH3_of_ne R ω
  · rintro h rfl
    exact not_refH3_chiT R h

#print axioms Describability.CantorSpace.prop12_H3

end Describability.CantorSpace
