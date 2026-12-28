import Describability.RelTools
import Describability.RandomJudge

/-!
# The hypothesis "the respondent is a machine"

Theorem 2 of the paper is about the hypothesis ¬K, "the respondent is not a machine". This file
treats the other side: K, "the respondent is a machine", and the two sides together.

**Results.**
1. K is verifiable in the limit by some method (`K_limitVerifiable`). Known: Kelly (1996),
   Example 3.5, pp. 55-57.
2. Main lemma: a computable method that settles on "yes" on every computable sequence says "yes" on
   all extensions of some finite sequence (`exists_cone`). Hence no computable method verifies K in
   the limit (`K_not_effLimitVerifiable`), and every effectively limit-verifiable hypothesis that
   contains K contains a whole cone (`cone_of_effLimitVerifiable`).
   Known: Kelly (1996), Proposition 7.12, p. 175, states more, namely K ∈ Σ⁰₃ ∖ Π⁰₃; see
   `K_not_effAlmostSure` and `Gradual.lean`. The main lemma is, in contrapositive form, the effective
   Baire category theorem: an effectively meager set omits some computable sequence (used e.g. in
   Brendle, Brooke-Taylor, Ng & Nies, arXiv:1404.2839, p. 9).
3. Relative to an oracle x (`same_kind`): a judge with the power of x can verify neither that the
   respondent is of its own kind, nor that it is not.
4. The *computable* judge that uses randomness: K is not p-verifiable for p > 1/2 (`effTwoSided_K_iff`), and,
   unlike ¬K, not verifiable with probability 1 either (`K_not_effAlmostSure`,
   `almostSure_asymmetry`).

**Proof idea of the main lemma.** If every finite sequence had an extension on which M says "no",
a program could look for one, append it, and repeat. The sequence built is computable, and M says
"no" on it infinitely often.
-/

namespace Describability.MachineSide

open MeasureTheory Set Filter Topology PiNat
open Describability.CantorSpace Describability.Interactive Describability.Oracle
open Describability.RandomJudge

/-! ## Finite sequences and cones -/

-- Auxiliary lemma for the machine side; no separate counterpart in the paper (formalization tool).
theorem prefix_pref {σ : List Bool} {ω : Cantor} (h : ω ∈ cyl σ) {t : ℕ} (ht : σ.length ≤ t) :
    σ <+: pref ω t := by
  rw [List.prefix_iff_eq_take, take_pref ω ht]
  exact h.symm

#print axioms Describability.MachineSide.prefix_pref

-- Auxiliary lemma for the machine side; no separate counterpart in the paper (formalization tool).
theorem pad_mem_cyl (σ : List Bool) : (fun n => σ.getD n false) ∈ cyl σ := by
  refine List.ext_getElem (by simp [pref]) fun i h1 h2 => ?_
  simp [pref, List.getD_eq_getElem?_getD]

#print axioms Describability.MachineSide.pad_mem_cyl

-- Auxiliary lemma for the machine side; no separate counterpart in the paper (formalization tool).
theorem isOpen_cyl (σ : List Bool) : IsOpen (cyl σ) :=
  isOpen_pref σ.length fun l => l = σ

#print axioms Describability.MachineSide.isOpen_cyl

-- Auxiliary lemma for the machine side; no separate counterpart in the paper (formalization tool).
/-- Every cone has a member that is not computable from x. -/
theorem exists_not_recFn (x : ℕ → ℕ) (σ : List Bool) : ∃ ω ∈ cyl σ, ¬ RecFn x ω := by
  by_contra h
  push Not at h
  exact not_countable_of_isOpen _ (isOpen_cyl σ) ⟨_, pad_mem_cyl σ⟩
    ((countable_recFn x).mono fun ω hω => h ω hω)

#print axioms Describability.MachineSide.exists_not_recFn

-- Auxiliary lemma for the machine side; no separate counterpart in the paper (formalization tool).
/-- The limit of a chain of longer and longer finite sequences. -/
theorem pref_chain {s : ℕ → List Bool} (h : ∀ n, s n ++ [false] <+: s (n + 1)) (n : ℕ) :
    n ≤ (s n).length ∧ pref (fun k => (s (k + 1)).getD k false) (s n).length = s n := by
  have hlen : ∀ n, n ≤ (s n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := (h n).length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
  have hmono : ∀ m n, m ≤ n → s m <+: s n := fun m n hmn => by
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => exact ih.trans ((List.prefix_append _ _).trans (h n))
  have hget : ∀ {l l' : List Bool} {i : ℕ}, l <+: l' → i < l.length →
      l'.getD i false = l.getD i false := by
    rintro l _ i ⟨r, rfl⟩ hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  refine ⟨hlen n, List.ext_getElem (by simp [pref]) fun i h1 h2 => ?_⟩
  have hi : i < (s (i + 1)).length := hlen (i + 1)
  have e : (s (i + 1)).getD i false = (s n).getD i false := by
    rcases le_total (i + 1) n with hle | hle
    · exact (hget (hmono _ _ hle) hi).symm
    · exact hget (hmono _ _ hle) h2
  simp only [pref, List.getElem_ofFn]
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

#print axioms Describability.MachineSide.pref_chain

/-! ## The main lemma -/

/-- Main lemma relative to an oracle, inside the cone of σ₀. If a method M computable from x settles
on "yes" on every x-computable sequence that begins with σ₀, then some extension σ of σ₀ is such
that M says "yes" on every extension of σ.

Label: variant of a known result (the effective Baire category theorem, relativized). -/
theorem exists_cone_rel {x : ℕ → ℕ} {M : List Bool → Bool} (hM : RecFn x M) (σ₀ : List Bool)
    (h : ∀ ω ∈ cyl σ₀, RecFn x ω → ∃ s, ∀ t ≥ s, M (pref ω t) = true) :
    ∃ σ, σ₀ <+: σ ∧ ∀ τ, σ <+: τ → M τ = true := by
  by_contra hno
  push Not at hno
  -- the search: a proper extension on which M says "no"
  let F : List Bool × List Bool → Bool → Bool := fun p b =>
    !decide (p.1.take σ₀.length = σ₀) ||
      (decide (p.2.take (p.1 ++ [false]).length = p.1 ++ [false]) && !b)
  have hF : Computable₂ F := by
    have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
    have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    have hnot : Primrec (fun b : Bool => !b) := Primrec.dom_bool _
    have h1 : Primrec fun q : (List Bool × List Bool) × Bool => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have h2 : Primrec fun q : (List Bool × List Bool) × Bool => q.1.1 ++ [false] :=
      Primrec.list_append.comp h1 (Primrec.const [false])
    exact (hor.comp (hnot.comp (Primrec.eq.decide.comp (Primrec.list_take.comp
      (Primrec.const σ₀.length) h1) (Primrec.const σ₀))) (hand.comp (Primrec.eq.decide.comp
        (Primrec.list_take.comp (Primrec.list_length.comp h2) (Primrec.snd.comp Primrec.fst)) h2)
          (hnot.comp Primrec.snd))).to_comp
  have hP : RecFn x fun p : List Bool × List Bool => F p (M p.2) :=
    (hM.comp Computable.snd).map hF
  have hex : ∀ σ : List Bool, ∃ τ, F (σ, τ) (M τ) = true := by
    intro σ
    by_cases hσ : σ.take σ₀.length = σ₀
    · obtain ⟨τ, h1, h2⟩ := hno (σ ++ [false])
        ((List.prefix_iff_eq_take.2 hσ.symm).trans (List.prefix_append _ _))
      refine ⟨τ, ?_⟩
      simp only [F, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact Or.inr ⟨(List.prefix_iff_eq_take.1 h1).symm, by simpa using h2⟩
    · exact ⟨[], by simp [F, hσ]⟩
  obtain ⟨f, hf, hfs⟩ := RecFn.choice hP hex
  have hstep : ∀ σ, σ₀ <+: σ → σ ++ [false] <+: f σ ∧ M (f σ) = false := by
    intro σ hσ
    have := hfs σ
    simp only [F, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    rcases this with h1 | ⟨h1, h2⟩
    · exact absurd (List.prefix_iff_eq_take.1 hσ).symm h1
    · exact ⟨List.prefix_iff_eq_take.2 h1.symm, h2⟩
  -- iterate the search
  let s : ℕ → List Bool := fun n => f^[n] σ₀
  have hs0 : ∀ n, σ₀ <+: s n := by
    intro n
    induction n with
    | zero => exact List.prefix_rfl
    | succ n ih =>
      show σ₀ <+: f^[n + 1] σ₀
      rw [Function.iterate_succ_apply']
      exact ih.trans ((List.prefix_append _ _).trans (hstep _ ih).1)
  have hsucc : ∀ n, s (n + 1) = f (s n) := fun n => Function.iterate_succ_apply' f n σ₀
  have hchain : ∀ n, s n ++ [false] <+: s (n + 1) := fun n => by
    rw [hsucc]; exact (hstep _ (hs0 n)).1
  let ω : Cantor := fun k => (s (k + 1)).getD k false
  have hω : RecFn x ω := by
    have h1 : RecFn x fun n : ℕ => f^[n + 1] σ₀ := (hf.iterate σ₀).comp Computable.succ
    exact h1.map (F := fun k l => l.getD k false)
      ((Primrec.list_getD false).to_comp.comp Computable.snd Computable.fst)
  have hmem : ω ∈ cyl σ₀ := (pref_chain hchain 0).2
  obtain ⟨t, ht⟩ := h ω hmem hω
  have h1 := pref_chain hchain (t + 1)
  have h2 := ht (s (t + 1)).length (by have := h1.1; omega)
  rw [h1.2, hsucc, (hstep _ (hs0 t)).2] at h2
  exact Bool.noConfusion h2

#print axioms Describability.MachineSide.exists_cone_rel

/-- Main lemma. If a computable method M settles on "yes" on every computable sequence, then there
is a finite sequence σ such that M says "yes" on every extension of σ.

Label: variant of a known result (effective Baire category theorem). -/
theorem exists_cone {M : List Bool → Bool} (hM : Computable M)
    (h : ∀ ω : Cantor, Computable ω → ∃ s, ∀ t ≥ s, M (pref ω t) = true) :
    ∃ σ, ∀ τ, σ <+: τ → M τ = true := by
  obtain ⟨σ, -, hσ⟩ := exists_cone_rel (recFn_zero_iff.2 hM) [] fun ω _ hω =>
    h ω (recFn_zero_iff.1 hω)
  exact ⟨σ, hσ⟩

#print axioms Describability.MachineSide.exists_cone

/-! ## K: verifiable in the limit, but not by a machine -/

/-- Every countable hypothesis is verifiable in the limit by some method: a pointer moves along the
list of its members ("bumping pointer").

Label: known (Kelly 1996, p. 57, for K). -/
theorem limitVerifiable_of_countable {α : Type*} {H : Set (ℕ → α)} (hH : H.Countable) :
    LimitVerifiableN H := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => false, fun y => by
      simp only [mem_empty_iff_false, Bool.false_eq_true, imp_false, false_iff, not_exists]
      exact fun s hs => hs s le_rfl⟩
  · obtain ⟨f, rfl⟩ := hH.exists_eq_range hne
    refine ⟨sigmaM fun i l => decide (l = prefN (f i) l.length), fun y => ?_⟩
    rw [sigmaM_spec, mem_range]
    refine exists_congr fun i => ?_
    simp only [length_prefN, decide_eq_true_eq]
    constructor
    · rintro rfl m; rfl
    · intro h
      funext n
      have := congrArg (fun l => l[n]?) (h (n + 1))
      simp only [Interactive.getElem?_prefN, Nat.lt_succ_self, ite_true, Option.some.injEq] at this
      exact this.symm

#print axioms Describability.MachineSide.limitVerifiable_of_countable

/-- K, "the respondent is a machine", is verifiable in the limit by some (not computable) method.

Label: known (Kelly 1996, Example 3.5, pp. 55-57). -/
theorem K_limitVerifiable : LimitVerifiable K := limitVerifiable_of_countable countable_K

#print axioms Describability.MachineSide.K_limitVerifiable

/-- A hypothesis that a computable method verifies in the limit and that contains every machine
contains a whole cone: some finite sequence of answers after which everything is allowed.

Label: variant of a known result (an effectively meager set omits some computable sequence). -/
theorem cone_of_effLimitVerifiable {H : Set Cantor} (hH : EffLimitVerifiable H) (hK : K ⊆ H) :
    ∃ σ, cyl σ ⊆ H := by
  obtain ⟨M, hM, hs⟩ := hH
  obtain ⟨σ, hσ⟩ := exists_cone hM fun ω hω => (hs ω).1 (hK hω)
  exact ⟨σ, fun ω hω => (hs ω).2 ⟨σ.length, fun t ht => hσ _ (prefix_pref hω ht)⟩⟩

#print axioms Describability.MachineSide.cone_of_effLimitVerifiable

/-- No computable method verifies in the limit that the respondent is a machine.

Label: known. It follows from Kelly (1996), Proposition 7.12, p. 175 (K ∈ Σ⁰₃ ∖ Π⁰₃). The proof here
is direct. Exercise 7.13 (pp. 188-189) asks for a direct argument for the stronger statement
K ∉ Π⁰₃; that is `K_not_effAlmostSure` together with `effAlmostSure_iff`; in terms of
gradual verification it is `K_not_effGradual`. -/
theorem K_not_effLimitVerifiable : ¬ EffLimitVerifiable K := fun h => by
  obtain ⟨σ, hσ⟩ := cone_of_effLimitVerifiable h Subset.rfl
  obtain ⟨ω, h1, h2⟩ := exists_not_recFn (fun _ => 0) σ
  exact h2 (RecFn.of_computable _ (hσ h1))

#print axioms Describability.MachineSide.K_not_effLimitVerifiable

/-! ## Relative to an oracle -/

/-- The main lemma for hypotheses, relative to x. Label: variant of a known result. -/
theorem cone_of_effLimitVerifiableRel {x : ℕ → ℕ} {H : Set Cantor}
    (hH : EffLimitVerifiableRel x H) (hK : {ω : Cantor | RecFn x ω} ⊆ H) : ∃ σ, cyl σ ⊆ H := by
  obtain ⟨M, hM, hs⟩ := hH
  obtain ⟨σ, -, hσ⟩ := exists_cone_rel hM [] fun ω _ hω => (hs ω).1 (hK hω)
  exact ⟨σ, fun ω hω => (hs ω).2 ⟨σ.length, fun t ht => hσ _ (prefix_pref hω ht)⟩⟩

#print axioms Describability.MachineSide.cone_of_effLimitVerifiableRel

/-- A judge with the power of x and the hypothesis "the respondent is computable from x", K_x:
(1) some method verifies K_x in the limit; (2) no method computable from x does; (3) no method
computable from x verifies its negation either. So such a judge can verify neither that the
respondent is of its own kind, nor that it is not. (By `thm2_relativized`, in (3) no method at all
would do.)

Label: relativization of known results (Kelly 1996, Example 3.5 and Proposition 7.12). -/
theorem same_kind (x : ℕ → ℕ) :
    LimitVerifiable {ω : Cantor | RecFn x ω} ∧
      ¬ EffLimitVerifiableRel x {ω : Cantor | RecFn x ω} ∧
      ¬ EffLimitVerifiableRel x {ω : Cantor | ¬ RecFn x ω} := by
  refine ⟨limitVerifiable_of_countable (countable_recFn x), fun h => ?_, fun ⟨M, _, hM⟩ =>
    thm2_relativized x ⟨M, hM⟩⟩
  obtain ⟨σ, hσ⟩ := cone_of_effLimitVerifiableRel h Subset.rfl
  obtain ⟨ω, h1, h2⟩ := exists_not_recFn x σ
  exact h2 (hσ h1)

#print axioms Describability.MachineSide.same_kind

/-! ## The judge that uses randomness -/

/-- An arbitrary judge p-verifies K for every p ≤ 1 (contrast to `effTwoSided_K_iff`).

Label: consequence of a known result. -/
theorem twoSided_K {p : ℝ} (hp1 : p ≤ 1) : TwoSided p K := by
  rcases le_or_gt p (1 / 2) with hp | hp
  · exact (twoSided_trivial hp K).gap
  · exact (twoSided_iff hp hp1 K).2 K_limitVerifiable

#print axioms Describability.MachineSide.twoSided_K

/-- A computable judge that uses randomness p-verifies "the respondent is a machine" exactly for
p ≤ 1/2, where p-verification says nothing (`twoSided_trivial`).

Label: we do not know whether it is new; it combines a known result (`K_not_effLimitVerifiable`)
with `effTwoSided_iff`. -/
theorem effTwoSided_K_iff {p : ℝ} : EffTwoSided p K ↔ p ≤ 1 / 2 := by
  refine ⟨fun h => ?_, fun hp => twoSided_trivial hp _⟩
  by_contra hp
  push Not at hp
  have hp1 : p ≤ 1 := by
    obtain ⟨M, -, hM⟩ := h
    exact ((hM fun _ => false).1 (Computable.const false)).trans measureReal_le_one
  exact K_not_effLimitVerifiable ((effTwoSided_iff hp hp1 K).1 h)

#print axioms Describability.MachineSide.effTwoSided_K_iff

/-- With one-sided error K is p-verifiable by a computable judge for no p > 0.

Label: as for `effTwoSided_K_iff`. -/
theorem effOneSided_K {p : ℝ} (hp : 0 < p) : ¬ EffOneSided p K := fun h => by
  have hp1 : p ≤ 1 := by
    obtain ⟨M, -, hM⟩ := h
    exact ((hM fun _ => false).1 (Computable.const false)).trans measureReal_le_one
  exact K_not_effLimitVerifiable ((effOneSided_iff hp hp1 K).1 h)

#print axioms Describability.MachineSide.effOneSided_K

/-- A hypothesis that a computable judge with coin tosses verifies with probability 1 and that
contains every machine contains "almost every" sequence in the sense of category (it is comeager).

Label: variant of a known result (effective Baire category theorem). -/
theorem residual_of_effAlmostSure {H : Set Cantor} (hH : EffAlmostSureVerifiable H)
    (hK : K ⊆ H) : H ∈ residual Cantor := by
  obtain ⟨V, hV, hs⟩ := (effAlmostSure_iff H).1 hH
  let U : ℕ → Set Cantor := fun e => ⋃ n, {ω | ∀ τ, pref ω n <+: τ → V e τ = true}
  have hUo : ∀ e, IsOpen (U e) := fun e =>
    isOpen_iUnion fun n => isOpen_pref n fun l => ∀ τ, l <+: τ → V e τ = true
  have hUd : ∀ e, Dense (U e) := fun e => by
    rw [dense_iff_inter_open]
    rintro O hO ⟨y, hy⟩
    obtain ⟨_, ⟨z, n, rfl⟩, hyv, hvO⟩ :=
      (isTopologicalBasis_cylinders fun _ : ℕ => Bool).exists_subset_of_mem_open hy hO
    rw [← mem_cylinder_iff_eq.1 hyv] at hvO
    obtain ⟨σ, h1, h2⟩ := exists_cone_rel
      (recFn_zero_iff.2 (hV.comp (Computable.const e) Computable.id)) (pref y n)
      fun ω _ hω => (hs ω).1 (hK (recFn_zero_iff.1 hω)) e
    refine ⟨fun k => σ.getD k false, hvO ?_, mem_iUnion.2 ⟨σ.length, ?_⟩⟩
    · rw [← pref_eq_iff_mem_cylinder]
      have hle : n ≤ σ.length := by simpa [pref] using h1.length_le
      have h3 := pad_mem_cyl σ
      rw [cyl, mem_ofPred_eq] at h3
      rw [← take_pref _ hle, h3, List.prefix_iff_eq_take.1 h1]
      simp [pref]
    · intro τ hτ
      have h3 := pad_mem_cyl σ
      rw [cyl, mem_ofPred_eq] at h3
      rw [h3] at hτ
      exact h2 τ hτ
  refine Filter.mem_of_superset
    (countable_iInter_mem.2 fun e => residual_of_dense_open (hUo e) (hUd e)) fun ω hω => ?_
  refine (hs ω).2 fun e => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hω e)
  refine ⟨n, fun t ht => hn _ ?_⟩
  rw [List.prefix_iff_eq_take]
  have : (pref ω n).length = n := by simp [pref]
  rw [this]
  exact (take_pref ω ht).symm

#print axioms Describability.MachineSide.residual_of_effAlmostSure

/-- No computable judge with coin tosses verifies K, "the respondent is a machine", with
probability 1.

Label: variant of a known result. By `effAlmostSure_iff` the statement says K ∉ Π⁰₃, which is part
of Proposition 7.12 of Kelly (1996), p. 175; the reading with a judge who tosses coins is ours. -/
theorem K_not_effAlmostSure : ¬ EffAlmostSureVerifiable K := fun h => by
  have h1 := residual_of_effAlmostSure h Subset.rfl
  have h2 : (⋂ ω ∈ K, ({ω}ᶜ : Set Cantor)) ∈ residual Cantor :=
    (countable_bInter_mem countable_K).2 fun ω _ =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton' ω)
  obtain ⟨ω, hω, hω'⟩ := (dense_of_mem_residual (inter_mem h1 h2)).nonempty
  exact mem_iInter₂.1 hω' ω hω rfl

#print axioms Describability.MachineSide.K_not_effAlmostSure

/-- The two sides together: a computable judge with coin tosses verifies with probability 1 that the
respondent is not a machine, but no such judge verifies with probability 1 that it is one.

Label: each half is the coin-toss reading of K ∈ Σ⁰₃ ∖ Π⁰₃ (Kelly 1996, Proposition 7.12, p. 175). -/
theorem almostSure_asymmetry :
    EffAlmostSureVerifiable (Kᶜ : Set Cantor) ∧ ¬ EffAlmostSureVerifiable K :=
  ⟨almostSure_notK, K_not_effAlmostSure⟩

#print axioms Describability.MachineSide.almostSure_asymmetry

end Describability.MachineSide
