import Describability.OracleThm14
import Describability.Thm4bc

/-!
# The judge that uses randomness

In the paper: Section 4.5 and Section 5.8 (first open question): does Theorem 2 survive if the judge
may toss coins? For every fixed outcome r of the coin tosses the judge is a deterministic judge and
errs somewhere (Theorem 2), but the place of the error may depend on r.

**Model.** A judge is a map M : Ω → (List α → Bool) on a probability space (Ω, μ); for the coin
Ω = {0,1}^ℕ and μ = `coin half`. `Settles M y` is the event that M, with its random bits, settles
permanently on "yes" along y. The verdicts have to be events (`MeasurableJudge`); then so is
`Settles M y` (`measurableSet_settles`). Without this assumption it can fail
(`settles_not_measurable`).

The judge is *effective* (`EffJudge`) if one computable program computes M^r(l) from l with the
oracle r, for every r.

**Notions.** For real numbers a < b: `GapVerifiable a b H`: on H the judge settles on "yes" with
probability at least b, outside H with probability at most a. Two-sided p-verification is
(a, b) = (1 - p, p), one-sided p-verification is (0, p). `AlmostSureVerifiable H`: the judge settles
on "yes" with probability 1 exactly on H.

**Results.**
1. For every judge and every threshold c, {y : μ(Settles M y) > c} is verifiable in the limit by a
   deterministic judge (`cutpoint_limitVerifiable`); effectively so for an effective judge and
   rational c, uniformly in c (`cutpoint_eff`).
2. Hence for a < b randomness adds nothing: `gap_iff`, `twoSided_iff` (p > 1/2), `oneSided_iff`
   (p > 0), and the effective forms. For p ≤ 1/2 the two-sided notion is empty: one coin toss
   verifies every hypothesis (`twoSided_trivial`).
3. For ¬K: two-sided p-verifiable iff p ≤ 1/2, also effectively (`twoSided_notK_iff`,
   `effTwoSided_notK_iff`); never one-sidedly (`oneSided_notK`); no threshold separates
   (`notK_no_cutpoint`).
4. What does become possible: some computable judge settles on "yes" with probability 1 exactly on
   ¬K (`almostSure_notK`). In general the hypotheses verifiable almost surely are the countable
   intersections of hypotheses verifiable in the limit, Π⁰₃ (`almostSure_iff`,
   `effAlmostSure_iff`).
5. Theorem 9, Corollary 10 (singleton, verification) and Theorem 14 hold for effective random judges with p > 1/2
   (`random_thm9`, `random_cor10_singleton`, `random_thm14_iff`); Theorem 9 fails for p ≤ 1/2 and
   for almost sure verification (`thm9_fails_half`, `thm9_fails_almostSure`).
6. Interactive random judges: `RandomInteractive.lean`.

**Proof idea.** Let S_N be the event "yes from time N on". For fixed N the probability of S_N is
the limit of a decreasing sequence that depends on longer and longer initial segments of y. So
{y : μ(S_N) ≥ q} is closed, and {y : μ(Settles M y) > c} is a countable union of closed sets. No
form of the Kuratowski–Ulam theorem is needed (it would not apply: measure on the side of the coin,
category on the side of the respondent). For finite automata the topological part is known (Chadha,
Sistla & Viswanathan 2011, Lemma 3.2, in the dual form).
-/

namespace Describability.RandomJudge

open MeasureTheory Set Filter Topology
open Describability.CantorSpace Describability.Interactive
open scoped ENNReal

/-! ## Limit verification from a list of closed conditions -/

section Sigma2

variable {α : Type*}

/-- The condition i has not been refuted on any initial segment of l. -/
def alive (R : ℕ → List α → Bool) (i : ℕ) (l : List α) : Bool :=
  (List.range (l.length + 1)).all fun m => R i (l.take m)

/-- The method for "some condition i holds forever": say "yes" if the least condition that was
unrefuted one step earlier is still unrefuted. -/
def sigmaM (R : ℕ → List α → Bool) (l : List α) : Bool :=
  (List.range (l.length + 1)).any fun i => alive R i l &&
    (List.range i).all fun j => !alive R j (l.take (l.length - 1))

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem alive_prefN (R : ℕ → List α → Bool) (i : ℕ) (y : ℕ → α) (n : ℕ) :
    alive R i (prefN y n) = true ↔ ∀ m ≤ n, R i (prefN y m) = true := by
  simp only [alive, length_prefN, List.all_eq_true, List.mem_range, Nat.lt_succ_iff]
  exact forall₂_congr fun m hm => by rw [take_prefN y hm]

#print axioms Describability.RandomJudge.alive_prefN

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem sigmaM_prefN (R : ℕ → List α → Bool) (y : ℕ → α) (n : ℕ) :
    sigmaM R (prefN y n) = true ↔ ∃ i ≤ n, (∀ m ≤ n, R i (prefN y m) = true) ∧
      ∀ j < i, ¬ ∀ m ≤ n - 1, R j (prefN y m) = true := by
  simp only [sigmaM, length_prefN, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, alive_prefN, List.all_eq_true, Bool.not_eq_true',
    take_prefN y (Nat.sub_le n 1)]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun j _ => ?_
  rw [← alive_prefN, Bool.not_eq_true]

#print axioms Describability.RandomJudge.sigmaM_prefN

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- The method settles on "yes" exactly if some condition is never refuted (Σ⁰₂ normal form). -/
theorem sigmaM_spec (R : ℕ → List α → Bool) (y : ℕ → α) :
    (∃ s, ∀ t ≥ s, sigmaM R (prefN y t) = true) ↔ ∃ i, ∀ m, R i (prefN y m) = true := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    have hs' := fun t ht => (sigmaM_prefN R y t).1 (hs t ht)
    choose! i _ h2 h3 using hs'
    have hstep : ∀ t ≥ s, 1 ≤ t → i (t + 1) = i t := by
      intro t ht h1
      apply le_antisymm
      · by_contra hlt
        exact h3 (t + 1) (by omega) (i t) (by omega) fun m hm => h2 t ht m (by omega)
      · by_contra hlt
        exact h3 t ht (i (t + 1)) (by omega) fun m hm => h2 (t + 1) (by omega) m (by omega)
    have hconst : ∀ k, i (s + 1 + k) = i (s + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [← ih]; exact hstep (s + 1 + k) (by omega) (by omega)
    refine ⟨i (s + 1), fun m => ?_⟩
    have := h2 (s + 1 + m) (by omega) m (by omega)
    rwa [hconst] at this
  · intro h
    let i := Nat.find h
    have hi : ∀ m, R i (prefN y m) = true := Nat.find_spec h
    have hdead : ∀ j < i, ∃ m, ¬ R j (prefN y m) = true := fun j hj => by
      have := Nat.find_min h hj
      push Not at this
      obtain ⟨m, hm⟩ := this
      exact ⟨m, by simpa using hm⟩
    choose! d hd using hdead
    refine ⟨i + 1 + (Finset.range i).sup d, fun t ht => ?_⟩
    rw [sigmaM_prefN]
    refine ⟨i, by omega, fun m _ => hi m, fun j hj hall => hd j hj (hall _ ?_)⟩
    have := Finset.le_sup (f := d) (Finset.mem_range.2 hj)
    omega

#print axioms Describability.RandomJudge.sigmaM_spec

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem computable_alive {β : Type*} [Primcodable α] [Primcodable β]
    {R : β → ℕ → List α → Bool}
    (hR : Computable fun p : β × ℕ × List α => R p.1 p.2.1 p.2.2) :
    Computable fun p : β × ℕ × List α => alive (R p.1) p.2.1 p.2.2 := by
  have e : Computable fun p : (β × ℕ × List α) × ℕ =>
      ((p.1.1, p.1.2.1, p.1.2.2.take p.2) : β × ℕ × List α) :=
    (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.list_take.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to_comp
  have hb : Computable₂ fun (p : β × ℕ × List α) (m : ℕ) => R p.1 p.2.1 (p.2.2.take m) :=
    (hR.comp e).of_eq fun _ => rfl
  exact computable_list_all (f := fun p : β × ℕ × List α => List.range (p.2.2.length + 1))
    (p := fun p m => R p.1 p.2.1 (p.2.2.take m))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.snd)))).to_comp hb

#print axioms Describability.RandomJudge.computable_alive

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem computable_sigmaM {β : Type*} [Primcodable α] [Primcodable β]
    {R : β → ℕ → List α → Bool}
    (hR : Computable fun p : β × ℕ × List α => R p.1 p.2.1 p.2.2) :
    Computable₂ fun (b : β) (l : List α) => sigmaM (R b) l := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
  have hal := computable_alive hR
  have e1 : Computable fun p : (β × List α) × ℕ => ((p.1.1, p.2, p.1.2) : β × ℕ × List α) :=
    (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair Primrec.snd
      (Primrec.snd.comp Primrec.fst))).to_comp
  have h1 : Computable fun p : (β × List α) × ℕ => alive (R p.1.1) p.2 p.1.2 :=
    (hal.comp e1).of_eq fun _ => rfl
  have e2 : Computable fun p : ((β × List α) × ℕ) × ℕ =>
      ((p.1.1.1, p.2, p.1.1.2.take (p.1.1.2.length - 1)) : β × ℕ × List α) := by
    have hl : Primrec fun p : ((β × List α) × ℕ) × ℕ => p.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    exact (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
      Primrec.snd (Primrec.list_take.comp (Primrec.nat_sub.comp (Primrec.list_length.comp hl)
        (Primrec.const 1)) hl))).to_comp
  have h2 : Computable₂ fun (p : (β × List α) × ℕ) (j : ℕ) =>
      !alive (R p.1.1) j (p.1.2.take (p.1.2.length - 1)) :=
    (hnot.comp (hal.comp e2)).of_eq fun _ => rfl
  have h3 : Computable fun p : (β × List α) × ℕ => (List.range p.2).all fun j =>
      !alive (R p.1.1) j (p.1.2.take (p.1.2.length - 1)) :=
    computable_list_all (f := fun p : (β × List α) × ℕ => List.range p.2)
      (p := fun p j => !alive (R p.1.1) j (p.1.2.take (p.1.2.length - 1)))
      (Primrec.list_range.comp Primrec.snd).to_comp h2
  have h4 : Computable₂ fun (p : β × List α) (i : ℕ) => alive (R p.1) i p.2 &&
      (List.range i).all fun j => !alive (R p.1) j (p.2.take (p.2.length - 1)) :=
    (hand.comp h1 h3).of_eq fun _ => rfl
  exact computable_list_any (f := fun p : β × List α => List.range (p.2.length + 1))
    (p := fun p i => alive (R p.1) i p.2 &&
      (List.range i).all fun j => !alive (R p.1) j (p.2.take (p.2.length - 1)))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      Primrec.snd))).to_comp h4

#print axioms Describability.RandomJudge.computable_sigmaM

end Sigma2

/-! ## The random judge -/

section Model

variable {Ω : Type*} {α : Type*}

/-- The event that the judge M, with its random bits, settles permanently on "yes" along y. -/
def Settles (M : Ω → List α → Bool) (y : ℕ → α) : Set Ω :=
  {r | ∃ s, ∀ t ≥ s, M r (prefN y t) = true}

/-- The verdict on every initial segment is an event. -/
def MeasurableJudge [MeasurableSpace Ω] (M : Ω → List α → Bool) : Prop :=
  ∀ l, MeasurableSet {r | M r l = true}

/-- The judge has said "no" on l at some time from N on. -/
def NoFrom (M : Ω → List α → Bool) (N : ℕ) (l : List α) : Set Ω :=
  {r | ∃ t, N ≤ t ∧ t ≤ l.length ∧ M r (l.take t) = false}

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem measurableSet_noFrom [MeasurableSpace Ω] {M : Ω → List α → Bool} (hM : MeasurableJudge M)
    (N : ℕ) (l : List α) : MeasurableSet (NoFrom M N l) := by
  have : NoFrom M N l = ⋃ t, ⋃ (_ : N ≤ t ∧ t ≤ l.length), {r | M r (l.take t) = true}ᶜ := by
    ext r; simp [NoFrom, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => (hM _).compl

#print axioms Describability.RandomJudge.measurableSet_noFrom

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem settles_eq (M : Ω → List α → Bool) (y : ℕ → α) :
    Settles M y = ⋃ N, (⋃ m, NoFrom M N (prefN y m))ᶜ := by
  ext r
  simp only [Settles, mem_ofPred_eq, mem_iUnion, mem_compl_iff, NoFrom, length_prefN, not_exists,
    not_and, Bool.not_eq_false]
  refine exists_congr fun s => ⟨fun h m t h1 h2 => by rw [take_prefN y h2]; exact h t h1,
    fun h t ht => ?_⟩
  have := h t t ht le_rfl
  rwa [take_prefN y le_rfl] at this

#print axioms Describability.RandomJudge.settles_eq

/-- In the paper: Section 4.5, random judge: "the judge settles on yes" is an event, provided every
single verdict is one. -/
theorem measurableSet_settles [MeasurableSpace Ω] {M : Ω → List α → Bool} (hM : MeasurableJudge M)
    (y : ℕ → α) : MeasurableSet (Settles M y) := by
  rw [settles_eq]
  exact MeasurableSet.iUnion fun N =>
    (MeasurableSet.iUnion fun m => measurableSet_noFrom hM N _).compl

#print axioms Describability.RandomJudge.measurableSet_settles

/-- In the paper: Section 4.5, random judge: for a completely arbitrary map M the event can fail to
be a Borel set, so the assumption `MeasurableJudge` cannot be dropped from `measurableSet_settles`.

Proof by cardinality: the Cantor space has more subsets than Borel subsets. -/
theorem settles_not_measurable :
    ∃ M : Cantor → List α → Bool, ∀ y, ¬ MeasurableSet (Settles M y) := by
  classical
  have hA : ∃ A : Set Cantor, ¬ MeasurableSet A := by
    by_contra h
    push Not at h
    have h1 := MeasurableSpace.cardinal_measurableSet_le_continuum
      (s := {A : Set Cantor | ∃ l : List Bool, A = cyl l}) (by
        refine le_trans ?_ Cardinal.aleph0_le_continuum
        have : ({A : Set Cantor | ∃ l : List Bool, A = cyl l}).Countable :=
          (countable_range (fun l : List Bool => cyl l)).mono (by rintro A ⟨l, rfl⟩; exact ⟨l, rfl⟩)
        exact Cardinal.le_aleph0_iff_set_countable.2 this)
    have hgen : (inferInstance : MeasurableSpace Cantor) ≤ MeasurableSpace.generateFrom
        {A : Set Cantor | ∃ l : List Bool, A = cyl l} := by
      refine iSup_le fun i => ?_
      rintro _ ⟨T, -, rfl⟩
      have e : (fun ω : Cantor => ω i) ⁻¹' T =
          ⋃ l ∈ {l : List Bool | l.length = i + 1 ∧ l.getD i false ∈ T}, cyl l := by
        ext ω
        simp only [mem_preimage, mem_iUnion, exists_prop, mem_ofPred_eq, cyl]
        constructor
        · intro h
          exact ⟨pref ω (i + 1), ⟨length_pref _ _, by rwa [getD_pref ω (Nat.lt_succ_self i)]⟩,
            by rw [length_pref]⟩
        · rintro ⟨l, ⟨h1, h2⟩, h3⟩
          rw [h1] at h3
          rwa [← h3, getD_pref ω (Nat.lt_succ_self i)] at h2
      rw [e]
      exact MeasurableSet.biUnion (to_countable _) fun l _ =>
        MeasurableSpace.measurableSet_generateFrom ⟨l, rfl⟩
    have h2 : Cardinal.mk (Set Cantor) ≤ Cardinal.continuum := by
      refine le_trans ?_ h1
      refine Cardinal.mk_le_of_injective
        (f := fun A : Set Cantor => ⟨A, hgen A (h A)⟩) fun A B hAB => congrArg Subtype.val hAB
    rw [Cardinal.mk_set, mk_cantor] at h2
    exact absurd h2 (not_le.2 (Cardinal.cantor _))
  obtain ⟨A, hA⟩ := hA
  refine ⟨fun r _ => decide (r ∈ A), fun y => ?_⟩
  have : Settles (fun r (_ : List α) => decide (r ∈ A)) y = A := by
    ext r
    simp only [Settles, mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun ⟨s, hs⟩ => hs s le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩
  rwa [this]

#print axioms Describability.RandomJudge.settles_not_measurable

variable [MeasurableSpace Ω]

/-- The condition "from time N on the judge says yes with probability at least c + 1/(k+1)", as far
as it can be checked on l. -/
def closedCond (μ : Measure Ω) (M : Ω → List α → Bool) (c : ℝ) (N k : ℕ) (l : List α) : Prop :=
  μ.real (NoFrom M N l) + (c + 1 / (k + 1)) ≤ 1

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- The set above a threshold as a union of closed conditions. -/
theorem cutpoint_normal (μ : Measure Ω) [IsProbabilityMeasure μ] {M : Ω → List α → Bool}
    (hM : MeasurableJudge M) (c : ℝ) (y : ℕ → α) :
    c < μ.real (Settles M y) ↔ ∃ N k : ℕ, ∀ m, closedCond μ M c N k (prefN y m) := by
  let U : ℕ → Set Ω := fun N => ⋃ m, NoFrom M N (prefN y m)
  have hUm : ∀ N, MeasurableSet (U N) := fun N =>
    MeasurableSet.iUnion fun m => measurableSet_noFrom hM N _
  have hmono : ∀ N, Monotone fun m => NoFrom M N (prefN y m) := by
    intro N m m' hmm r
    simp only [NoFrom, length_prefN, mem_ofPred_eq]
    rintro ⟨t, h1, h2, h3⟩
    refine ⟨t, h1, h2.trans hmm, ?_⟩
    rw [take_prefN y h2] at h3
    rwa [take_prefN y (h2.trans hmm)]
  have hanti : Monotone fun N => (U N)ᶜ := by
    intro N N' hN r hr
    simp only [U, NoFrom, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hr ⊢
    exact fun m t h => hr m t ⟨hN.trans h.1, h.2⟩
  have hS : Settles M y = ⋃ N, (U N)ᶜ := settles_eq M y
  have hlim : Tendsto (fun N => μ.real (U N)ᶜ) atTop (𝓝 (μ.real (Settles M y))) := by
    rw [hS]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop hanti)
  have hlimU : ∀ N, Tendsto (fun m => μ.real (NoFrom M N (prefN y m))) atTop
      (𝓝 (μ.real (U N))) := fun N =>
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (hmono N))
  constructor
  · intro h
    obtain ⟨N, hN⟩ := (hlim.eventually_const_lt h).exists
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hN)
    refine ⟨N, k, fun m => ?_⟩
    have h1 : μ.real (NoFrom M N (prefN y m)) ≤ μ.real (U N) :=
      measureReal_mono (subset_iUnion (fun m => NoFrom M N (prefN y m)) m)
    have h2 := probReal_compl_eq_one_sub (μ := μ) (hUm N)
    unfold closedCond
    linarith
  · rintro ⟨N, k, h⟩
    have h1 : μ.real (U N) ≤ 1 - (c + 1 / (k + 1)) :=
      le_of_tendsto' (hlimU N) fun m => by have := h m; unfold closedCond at this; linarith
    have h2 := probReal_compl_eq_one_sub (μ := μ) (hUm N)
    have h3 : μ.real (U N)ᶜ ≤ μ.real (Settles M y) := by
      rw [hS]; exact measureReal_mono (subset_iUnion (fun N => (U N)ᶜ) N)
    have h4 : (0 : ℝ) < 1 / (k + 1) := by positivity
    linarith

#print axioms Describability.RandomJudge.cutpoint_normal

/-- In the paper: Section 4.5, random judge, main step: for an arbitrary random judge (on any
probability space) and every threshold c, the respondents on whom the judge settles on "yes" with
probability greater than c form a hypothesis that a judge *without* randomness verifies in the
limit. -/
theorem cutpoint_limitVerifiable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : Ω → List α → Bool} (hM : MeasurableJudge M) (c : ℝ) :
    LimitVerifiableN {y : ℕ → α | c < μ.real (Settles M y)} := by
  classical
  refine ⟨sigmaM fun i l => decide (closedCond μ M c i.unpair.1 i.unpair.2 l), fun y => ?_⟩
  rw [sigmaM_spec, mem_ofPred_eq, cutpoint_normal μ hM]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨N, k, h⟩; exact ⟨Nat.pair N k, by simpa using h⟩
  · rintro ⟨i, h⟩; exact ⟨_, _, h⟩

#print axioms Describability.RandomJudge.cutpoint_limitVerifiable

end Model

/-! ## Effective judges -/

section Effective

variable {α : Type*} [Primcodable α]

/-- r ↦ g^r is computable from the oracle r, by one program for all r (the uniform form of
`Oracle.RecFn`): g^r(b) = c ⇔ ∃L D(b, c, r↾L). -/
def UnifComputable {β γ : Type*} [Primcodable β] [Primcodable γ] (g : Cantor → β → γ) : Prop :=
  ∃ D : β → γ → List Bool → Bool, Computable (fun p : β × γ × List Bool => D p.1 p.2.1 p.2.2) ∧
    ∀ r b c, g r b = c ↔ ∃ L, D b c (pref r L) = true

/-- The effective random judge: M^r(l) is computed from l and the coin tosses r. -/
def EffJudge (M : Cantor → List α → Bool) : Prop := UnifComputable M

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem measurableSet_unif {β γ : Type*} [Primcodable β] [Primcodable γ] {g : Cantor → β → γ}
    (hg : UnifComputable g) (b : β) (c : γ) : MeasurableSet {r | g r b = c} := by
  obtain ⟨D, -, hD⟩ := hg
  have : {r | g r b = c} = ⋃ L, {r : Cantor | D b c (pref r L) = true} := by
    ext r; simp [hD]
  rw [this]
  exact MeasurableSet.iUnion fun L => (isOpen_pref L fun l => D b c l = true).measurableSet

#print axioms Describability.RandomJudge.measurableSet_unif

/-- An effective judge is a measurable judge. -/
theorem EffJudge.measurable {M : Cantor → List α → Bool} (hM : EffJudge M) : MeasurableJudge M :=
  fun l => measurableSet_unif hM l true

#print axioms Describability.RandomJudge.EffJudge.measurable

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- A judge that reads as many random bits as it has seen answers is effective. -/
theorem effJudge_of_word {J : List Bool → List α → Bool} (hJ : Computable₂ J) :
    EffJudge fun r l => J (pref r l.length) l := by
  refine ⟨fun l b w => decide (w.length = l.length) && decide (J w l = b), ?_, fun r l b => ?_⟩
  · have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
    have h1 : Computable fun p : List α × Bool × List Bool =>
        decide (p.2.2.length = p.1.length) :=
      (Primrec.eq.decide.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_length.comp Primrec.fst)).to_comp
    have h2 : Computable fun p : List α × Bool × List Bool => J p.2.2 p.1 :=
      hJ.comp (Computable.snd.comp Computable.snd) Computable.fst
    have heq : Computable₂ fun (a b : Bool) => decide (a = b) := (Primrec.dom_bool₂ _).to_comp
    exact (hand.comp h1 (heq.comp h2 (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, length_pref]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨L, h1, h2⟩ => by rwa [h1] at h2⟩

#print axioms Describability.RandomJudge.effJudge_of_word

/-- The random word w already shows that the judge says "no" on l at some time from N on. -/
def noB (D : List α → Bool → List Bool → Bool) (N : ℕ) (l : List α) (w : List Bool) : Bool :=
  (List.range (l.length + 1)).any fun t => decide (N ≤ t) &&
    (List.range (w.length + 1)).any fun j => D (l.take t) false (w.take j)

/-- The checkable form of `closedCond` for c = a/(b+1): count the random words of length |l| that
show a "no". -/
def condB (D : List α → Bool → List Bool → Bool) (a b N k : ℕ) (l : List α) : Bool :=
  decide ((allLists l.length).countP (noB D N l) * ((b + 1) * (k + 1)) +
    (a * (k + 1) + (b + 1)) * 2 ^ l.length ≤ 2 ^ l.length * ((b + 1) * (k + 1)))

omit [Primcodable α] in
-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem noB_pref (D : List α → Bool → List Bool → Bool) (N : ℕ) (y : ℕ → α) (r : Cantor)
    (m L : ℕ) : noB D N (prefN y m) (pref r L) = true ↔
      ∃ t, N ≤ t ∧ t ≤ m ∧ ∃ j ≤ L, D (prefN y t) false (pref r j) = true := by
  simp only [noB, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, length_prefN, length_pref,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, h1, h2, j, h3, h4⟩
    rw [take_prefN y h1, take_pref r h3] at h4
    exact ⟨t, h2, h1, j, h3, h4⟩
  · rintro ⟨t, h2, h1, j, h3, h4⟩
    refine ⟨t, h1, h2, j, h3, ?_⟩
    rwa [take_prefN y h1, take_pref r h3]

#print axioms Describability.RandomJudge.noB_pref

omit [Primcodable α] in
-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- The probability of an event about the first L coin tosses, by counting words. -/
theorem coin_count (p : List Bool → Bool) (L : ℕ) :
    (coin half).real {r | p (pref r L) = true} = (allLists L).countP p * (2⁻¹ : ℝ) ^ L := by
  classical
  have hset : {r : Cantor | p (pref r L) = true} = {r | pref r L ∈ {τ : List Bool | p τ = true}} :=
    rfl
  rw [hset, measureReal_ev]
  have hc : ∀ s ∈ (CantorSpace.W L).filter (· ∈ {τ : List Bool | p τ = true}),
      (coin half).real (cyl s) = (2⁻¹ : ℝ) ^ L := by
    intro s hs
    rw [measureReal_def, coin_half_cyl, mem_W.1 (Finset.mem_filter.1 hs).1]
    simp
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  simp only [List.countP_eq_length_filter, CantorSpace.W]
  rw [← List.toFinset_card_of_nodup ((nodup_allLists L).filter _), List.toFinset_filter]
  congr 1

#print axioms Describability.RandomJudge.coin_count

omit [Primcodable α] in
-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem condB_iff (D : List α → Bool → List Bool → Bool) (a b N k : ℕ) (l : List α) :
    condB D a b N k l = true ↔ (coin half).real {r | noB D N l (pref r l.length) = true} +
      ((a : ℝ) / (b + 1) + 1 / (k + 1)) ≤ 1 := by
  rw [coin_count, condB, decide_eq_true_eq]
  set C := (allLists l.length).countP (noB D N l)
  have h2 : (0 : ℝ) < 2 ^ l.length := by positivity
  have hb : (0 : ℝ) < b + 1 := by positivity
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e : (C : ℝ) * 2⁻¹ ^ l.length + ((a : ℝ) / (b + 1) + 1 / (k + 1)) =
      (C * ((b + 1) * (k + 1)) + (a * (k + 1) + (b + 1)) * 2 ^ l.length) /
        (2 ^ l.length * ((b + 1) * (k + 1))) := by
    rw [inv_pow]; field_simp
  rw [e, div_le_one (by positivity)]
  exact_mod_cast Iff.rfl

#print axioms Describability.RandomJudge.condB_iff

omit [Primcodable α] in
-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- The checkable conditions hold forever exactly if the closed conditions do. -/
theorem condB_forever {M : Cantor → List α → Bool} {D : List α → Bool → List Bool → Bool}
    (hD : ∀ r l b, M r l = b ↔ ∃ L, D l b (pref r L) = true) (a b N k : ℕ) (y : ℕ → α) :
    (∀ m, condB D a b N k (prefN y m) = true) ↔
      ∀ m, closedCond (coin half) M ((a : ℝ) / (b + 1)) N k (prefN y m) := by
  let V : ℕ → Set Cantor := fun m => {r | noB D N (prefN y m) (pref r m) = true}
  let U : ℕ → Set Cantor := fun m => NoFrom M N (prefN y m)
  have hVU : ∀ m, V m ⊆ U m := by
    intro m r hr
    obtain ⟨t, h1, h2, j, -, h4⟩ := (noB_pref D N y r m m).1 hr
    refine ⟨t, h1, by simpa using h2, ?_⟩
    rw [take_prefN y h2]
    exact (hD _ _ _).2 ⟨j, h4⟩
  have hVmono : Monotone V := by
    intro m m' hm r hr
    obtain ⟨t, h1, h2, j, h3, h4⟩ := (noB_pref D N y r m m).1 hr
    exact (noB_pref D N y r m' m').2 ⟨t, h1, h2.trans hm, j, h3.trans hm, h4⟩
  have hUV : ∀ m, U m ⊆ ⋃ m', V m' := by
    rintro m r ⟨t, h1, h2, h3⟩
    rw [length_prefN] at h2
    rw [take_prefN y h2] at h3
    obtain ⟨j, hj⟩ := (hD _ _ _).1 h3
    exact mem_iUnion.2 ⟨max t j, (noB_pref D N y r _ _).2
      ⟨t, h1, le_max_left _ _, j, le_max_right _ _, hj⟩⟩
  have hlim : Tendsto (fun m => (coin half).real (V m)) atTop
      (𝓝 ((coin half).real (⋃ m, V m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hVmono)
  simp only [condB_iff, closedCond, length_prefN]
  constructor
  · intro h m
    have h1 : (coin half).real (⋃ m, V m) ≤ 1 - ((a : ℝ) / (b + 1) + 1 / (k + 1)) :=
      le_of_tendsto' hlim fun m => by have : (coin half).real (V m) + _ ≤ 1 := h m; linarith
    have h2 : (coin half).real (U m) ≤ (coin half).real (⋃ m, V m) := measureReal_mono (hUV m)
    have : (coin half).real (U m) + ((a : ℝ) / (b + 1) + 1 / (k + 1)) ≤ 1 := by linarith
    exact this
  · intro h m
    have h1 : (coin half).real (V m) ≤ (coin half).real (U m) := measureReal_mono (hVU m)
    have h2 : (coin half).real (U m) + ((a : ℝ) / (b + 1) + 1 / (k + 1)) ≤ 1 := h m
    have : (coin half).real (V m) + ((a : ℝ) / (b + 1) + 1 / (k + 1)) ≤ 1 := by linarith
    exact this

#print axioms Describability.RandomJudge.condB_forever

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem computable_noB {D : List α → Bool → List Bool → Bool}
    (hD : Computable fun p : List α × Bool × List Bool => D p.1 p.2.1 p.2.2) :
    Computable₂ fun (p : ℕ × List α) (w : List Bool) => noB D p.1 p.2 w := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have e : Computable fun p : (((ℕ × List α) × List Bool) × ℕ) × ℕ =>
      ((p.1.1.1.2.take p.1.2, false, p.1.1.2.take p.2) : List α × Bool × List Bool) :=
    (Primrec.pair (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.pair (Primrec.const false)
        (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp
          (Primrec.fst.comp Primrec.fst))))).to_comp
  have h1 : Computable₂ fun (p : ((ℕ × List α) × List Bool) × ℕ) (j : ℕ) =>
      D (p.1.1.2.take p.2) false (p.1.2.take j) := (hD.comp e).of_eq fun _ => rfl
  have h2 : Computable fun p : ((ℕ × List α) × List Bool) × ℕ =>
      (List.range (p.1.2.length + 1)).any fun j => D (p.1.1.2.take p.2) false (p.1.2.take j) :=
    computable_list_any (f := fun p : ((ℕ × List α) × List Bool) × ℕ =>
        List.range (p.1.2.length + 1))
      (p := fun p j => D (p.1.1.2.take p.2) false (p.1.2.take j))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
        (Primrec.snd.comp Primrec.fst)))).to_comp h1
  have h3 : Computable fun p : ((ℕ × List α) × List Bool) × ℕ => decide (p.1.1.1 ≤ p.2) :=
    (Primrec.nat_le.decide.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).to_comp
  have h4 : Computable₂ fun (p : (ℕ × List α) × List Bool) (t : ℕ) => decide (p.1.1 ≤ t) &&
      (List.range (p.2.length + 1)).any fun j => D (p.1.2.take t) false (p.2.take j) :=
    (hand.comp h3 h2).of_eq fun _ => rfl
  exact computable_list_any (f := fun p : (ℕ × List α) × List Bool =>
      List.range (p.1.2.length + 1))
    (p := fun p t => decide (p.1.1 ≤ t) &&
      (List.range (p.2.length + 1)).any fun j => D (p.1.2.take t) false (p.2.take j))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.fst)))).to_comp h4

#print axioms Describability.RandomJudge.computable_noB

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem computable_condB {D : List α → Bool → List Bool → Bool}
    (hD : Computable fun p : List α × Bool × List Bool => D p.1 p.2.1 p.2.2) :
    Computable fun p : (ℕ × ℕ) × ℕ × List α =>
      condB D p.1.1 p.1.2 p.2.1.unpair.1 p.2.1.unpair.2 p.2.2 := by
  let T := (ℕ × ℕ) × ℕ × List α
  have hl : Primrec fun p : (ℕ × ℕ) × ℕ × List α => p.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun p : (ℕ × ℕ) × ℕ × List α => p.2.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ × List α => p.2.1.unpair.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
  have hb : Primrec fun p : (ℕ × ℕ) × ℕ × List α => p.1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec fun p : (ℕ × ℕ) × ℕ × List α => p.1.1 := Primrec.fst.comp Primrec.fst
  have hpow : Primrec fun p : (ℕ × ℕ) × ℕ × List α => 2 ^ p.2.2.length := by
    have : Primrec fun n : ℕ => 2 ^ n :=
      (Primrec.nat_rec₁ (f := fun _ IH => IH * 2) 1
        (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n => by
          induction n with
          | zero => rfl
          | succ n ih => simp only [pow_succ]; rw [← ih]
    exact this.comp hl
  have hc : Computable fun p : (ℕ × ℕ) × ℕ × List α =>
      (allLists p.2.2.length).countP (noB D p.2.1.unpair.1 p.2.2) :=
    computable_list_countP (f := fun p : (ℕ × ℕ) × ℕ × List α => allLists p.2.2.length)
      (p := fun p w => noB D p.2.1.unpair.1 p.2.2 w) (primrec_allLists.comp hl).to_comp
      (((computable_noB hD).comp ((Primrec.pair (hN.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to_comp)
          Computable.snd).of_eq fun _ => rfl)
  have hbk := Primrec.nat_mul.comp hb hk
  have hadd := (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hk) hb) hpow)
  have hL : Computable fun p : (ℕ × ℕ) × ℕ × List α =>
      (allLists p.2.2.length).countP (noB D p.2.1.unpair.1 p.2.2) *
        ((p.1.2 + 1) * (p.2.1.unpair.2 + 1)) +
      (p.1.1 * (p.2.1.unpair.2 + 1) + (p.1.2 + 1)) * 2 ^ p.2.2.length :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hc hbk.to_comp)
      hadd.to_comp).of_eq fun _ => rfl
  exact (Primrec.nat_le.decide.to_comp.comp hL
    (Primrec.nat_mul.comp hpow hbk).to_comp).of_eq fun _ => rfl

#print axioms Describability.RandomJudge.computable_condB

/-- In the paper: Section 4.5, random judge, main step, effective form: for an effective random judge
one computable deterministic method, uniformly in the rational threshold a/(b+1), verifies in the
limit that the probability of settling on "yes" exceeds the threshold.

The method counts the finite random words on which a "no" has already appeared. -/
theorem cutpoint_eff {M : Cantor → List α → Bool} (hM : EffJudge M) :
    ∃ V : ℕ × ℕ → List α → Bool, Computable₂ V ∧ ∀ (a b : ℕ) (y : ℕ → α),
      ((a : ℝ) / (b + 1) < (coin half).real (Settles M y) ↔
        ∃ s, ∀ t ≥ s, V (a, b) (prefN y t) = true) := by
  have hm := hM.measurable
  obtain ⟨D, hDc, hD⟩ := hM
  refine ⟨fun c => sigmaM fun i l => condB D c.1 c.2 i.unpair.1 i.unpair.2 l,
    computable_sigmaM (R := fun (c : ℕ × ℕ) i l => condB D c.1 c.2 i.unpair.1 i.unpair.2 l)
      (computable_condB hDc), fun a b y => ?_⟩
  rw [sigmaM_spec, cutpoint_normal (coin half) hm]
  simp only [condB_forever hD]
  constructor
  · rintro ⟨N, k, h⟩; exact ⟨Nat.pair N k, by simpa using h⟩
  · rintro ⟨i, h⟩; exact ⟨_, _, h⟩

#print axioms Describability.RandomJudge.cutpoint_eff

end Effective

/-! ## Verification with a probability gap -/

section Gap

variable {α : Type*}

/-- Verification in the limit by a random judge with a probability gap: on H the judge settles on
"yes" with probability at least b, outside H with probability at most a. -/
def GapVerifiable (a b : ℝ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : Cantor → List α → Bool, MeasurableJudge M ∧ ∀ y,
    (y ∈ H → b ≤ (coin half).real (Settles M y)) ∧ (y ∉ H → (coin half).real (Settles M y) ≤ a)

/-- The effective version of `GapVerifiable`. -/
def EffGapVerifiable [Primcodable α] (a b : ℝ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : Cantor → List α → Bool, EffJudge M ∧ ∀ y,
    (y ∈ H → b ≤ (coin half).real (Settles M y)) ∧ (y ∉ H → (coin half).real (Settles M y) ≤ a)

/-- Two-sided p-verification: the verdict in the limit is right with probability at least p. -/
def TwoSided (p : ℝ) (H : Set (ℕ → α)) : Prop := GapVerifiable (1 - p) p H

/-- Effective two-sided p-verification. -/
def EffTwoSided [Primcodable α] (p : ℝ) (H : Set (ℕ → α)) : Prop := EffGapVerifiable (1 - p) p H

/-- One-sided p-verification: outside H the judge settles on "yes" with probability 0, on H with
probability at least p. -/
def OneSided (p : ℝ) (H : Set (ℕ → α)) : Prop := GapVerifiable 0 p H

/-- Effective one-sided p-verification. -/
def EffOneSided [Primcodable α] (p : ℝ) (H : Set (ℕ → α)) : Prop := EffGapVerifiable 0 p H

/-- In the paper: Section 4.5, random judge, general form: if some random judge on some probability
space separates H from its complement by a gap a < b, then a judge without randomness verifies H in
the limit. -/
theorem limitVerifiable_of_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : Ω → List α → Bool} (hM : MeasurableJudge M) {a b : ℝ}
    (hab : a < b) {H : Set (ℕ → α)} (h1 : ∀ y ∈ H, b ≤ μ.real (Settles M y))
    (h0 : ∀ y ∉ H, μ.real (Settles M y) ≤ a) : LimitVerifiableN H := by
  have : H = {y | a < μ.real (Settles M y)} := by
    ext y
    exact ⟨fun h => hab.trans_le (h1 y h), fun h => by
      by_contra hn; exact absurd h (not_lt.2 (h0 y hn))⟩
  rw [this]
  exact cutpoint_limitVerifiable μ hM a

#print axioms Describability.RandomJudge.limitVerifiable_of_gap

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- A judge that ignores the coin settles with probability 1 or 0. -/
theorem settles_const (M : List α → Bool) (y : ℕ → α) :
    ((∃ s, ∀ t ≥ s, M (prefN y t) = true) →
      (coin half).real (Settles (fun _ => M) y) = 1) ∧
    ((¬ ∃ s, ∀ t ≥ s, M (prefN y t) = true) →
      (coin half).real (Settles (fun _ => M) y) = 0) := by
  constructor
  · intro h
    have : Settles (fun _ : Cantor => M) y = univ := eq_univ_of_forall fun _ => h
    rw [this, probReal_univ]
  · intro h
    have : Settles (fun _ : Cantor => M) y = ∅ := eq_empty_of_forall_notMem fun _ => h
    rw [this, measureReal_empty]

#print axioms Describability.RandomJudge.settles_const

/-- In the paper: Section 4.5, random judge: with a gap 0 ≤ a < b ≤ 1 randomness adds nothing:
gap-verifiable = verifiable in the limit without randomness. -/
theorem gap_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (H : Set (ℕ → α)) :
    GapVerifiable a b H ↔ LimitVerifiableN H := by
  constructor
  · rintro ⟨M, hM, h⟩
    exact limitVerifiable_of_gap _ hM hab (fun y hy => (h y).1 hy) fun y hy => (h y).2 hy
  · rintro ⟨M, h⟩
    refine ⟨fun _ => M, fun l => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · by_cases hl : M l = true <;> simp [hl]
    · rw [(settles_const M y).1 ((h y).1 hy)]; exact hb
    · rw [(settles_const M y).2 (mt (h y).2 hy)]; exact ha

#print axioms Describability.RandomJudge.gap_iff

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem exists_threshold {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ m n : ℕ, a ≤ (m : ℝ) / (n + 1) ∧ (m : ℝ) / (n + 1) < b := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hab)
  have hpos : (0 : ℝ) < n + 1 := by positivity
  refine ⟨⌈a * (n + 1)⌉₊, n, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]; exact Nat.le_ceil _
  · rw [div_lt_iff₀ hpos]
    have h1 := Nat.ceil_lt_add_one (a := a * (n + 1)) (by positivity)
    rw [div_lt_iff₀ hpos] at hn
    nlinarith

#print axioms Describability.RandomJudge.exists_threshold

/-- In the paper: Section 4.5, random judge, effective form of `gap_iff`: a computable judge with
coin tosses and a gap verifies exactly what a computable judge without coin tosses verifies in the
limit. The gap may be any real numbers 0 ≤ a < b ≤ 1. -/
theorem effGap_iff [Primcodable α] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (H : Set (ℕ → α)) : EffGapVerifiable a b H ↔ EffLimitVerifiableN H := by
  constructor
  · rintro ⟨M, hM, h⟩
    obtain ⟨V, hV, hs⟩ := cutpoint_eff hM
    obtain ⟨m, n, h1, h2⟩ := exists_threshold ha hab
    refine ⟨V (m, n), hV.comp (Computable.const _) Computable.id, fun y => ?_⟩
    rw [← hs]
    refine ⟨fun hy => h2.trans_le ((h y).1 hy), fun hy => ?_⟩
    by_contra hn
    exact absurd hy (not_lt.2 (((h y).2 hn).trans h1))
  · rintro ⟨M, hMc, h⟩
    refine ⟨fun _ => M, effJudge_of_word (J := fun _ => M) (hMc.comp Computable.snd), fun y =>
      ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · rw [(settles_const M y).1 ((h y).1 hy)]; exact hb
    · rw [(settles_const M y).2 (mt (h y).2 hy)]; exact ha

#print axioms Describability.RandomJudge.effGap_iff

/-- In the paper: Section 4.5, random judge, two-sided error: for p > 1/2, two-sided
p-verifiable = verifiable in the limit. -/
theorem twoSided_iff {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (H : Set (ℕ → α)) :
    TwoSided p H ↔ LimitVerifiableN H :=
  gap_iff (by linarith) (by linarith) hp1 H

#print axioms Describability.RandomJudge.twoSided_iff

/-- In the paper: Section 4.5, random judge, two-sided error, effective form. -/
theorem effTwoSided_iff [Primcodable α] {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    (H : Set (ℕ → α)) : EffTwoSided p H ↔ EffLimitVerifiableN H :=
  effGap_iff (by linarith) (by linarith) hp1 H

#print axioms Describability.RandomJudge.effTwoSided_iff

/-- In the paper: Section 4.5, random judge, one-sided error: for every p > 0, one-sided
p-verifiable = verifiable in the limit. -/
theorem oneSided_iff {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (H : Set (ℕ → α)) :
    OneSided p H ↔ LimitVerifiableN H :=
  gap_iff le_rfl hp hp1 H

#print axioms Describability.RandomJudge.oneSided_iff

/-- In the paper: Section 4.5, random judge, one-sided error, effective form. -/
theorem effOneSided_iff [Primcodable α] {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (H : Set (ℕ → α)) :
    EffOneSided p H ↔ EffLimitVerifiableN H :=
  effGap_iff le_rfl hp hp1 H

#print axioms Describability.RandomJudge.effOneSided_iff

/-- The judge that looks at its first coin toss only. -/
def coinJudge (r : Cantor) (l : List α) : Bool := (pref r l.length).getD 0 false

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem coinJudge_settles (y : ℕ → α) : (coin half).real (Settles coinJudge y) = 1 / 2 := by
  have : Settles (coinJudge (α := α)) y = {r | r 0 = true} := by
    ext r
    simp only [Settles, mem_ofPred_eq, coinJudge, length_prefN]
    constructor
    · rintro ⟨s, hs⟩
      have := hs (s + 1) (by omega)
      rwa [getD_pref r (Nat.succ_pos s)] at this
    · intro h
      exact ⟨1, fun t ht => by rwa [getD_pref r (by omega)]⟩
  rw [this, measureReal_def, coin_first]
  simp [half]

#print axioms Describability.RandomJudge.coinJudge_settles

/-- In the paper: Section 4.5, random judge: for p ≤ 1/2 the two-sided notion is empty. One coin
toss, without a look at the respondent, p-verifies every hypothesis, and this judge is
computable. -/
theorem twoSided_trivial [Primcodable α] {p : ℝ} (hp : p ≤ 1 / 2) (H : Set (ℕ → α)) :
    EffTwoSided p H := by
  refine ⟨coinJudge, effJudge_of_word (J := fun w _ => w.getD 0 false)
    (((Primrec.list_getD false).comp Primrec.fst (Primrec.const 0)).to_comp), fun y => ?_⟩
  rw [coinJudge_settles]
  exact ⟨fun _ => hp, fun _ => by linarith⟩

#print axioms Describability.RandomJudge.twoSided_trivial

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem EffGapVerifiable.gap [Primcodable α] {a b : ℝ} {H : Set (ℕ → α)}
    (h : EffGapVerifiable a b H) : GapVerifiable a b H := by
  obtain ⟨M, hM, h⟩ := h; exact ⟨M, hM.measurable, h⟩

#print axioms Describability.RandomJudge.EffGapVerifiable.gap

end Gap

/-! ## Sure verification with a probability gap -/

section Sure

variable {α : Type*}

/-- The event that the random judge says "yes" at some time. -/
def Says {Ω : Type*} (M : Ω → List α → Bool) (y : ℕ → α) : Set Ω :=
  {r | ∃ n, M r (prefN y n) = true}

/-- Sure verification by a random judge with a probability gap. -/
def GapSurely (a b : ℝ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : Cantor → List α → Bool, MeasurableJudge M ∧ ∀ y,
    (y ∈ H → b ≤ (coin half).real (Says M y)) ∧ (y ∉ H → (coin half).real (Says M y) ≤ a)

/-- The effective version of `GapSurely`. -/
def EffGapSurely [Primcodable α] (a b : ℝ) (H : Set (ℕ → α)) : Prop :=
  ∃ M : Cantor → List α → Bool, EffJudge M ∧ ∀ y,
    (y ∈ H → b ≤ (coin half).real (Says M y)) ∧ (y ∉ H → (coin half).real (Says M y) ≤ a)

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem says_lt_iff {M : Cantor → List α → Bool} {V : ℕ → Set Cantor} {y : ℕ → α}
    (hV : Monotone V) (hU : ⋃ m, V m = Says M y) (c : ℝ) :
    c < (coin half).real (Says M y) ↔ ∃ m, c < (coin half).real (V m) := by
  have hlim : Tendsto (fun m => (coin half).real (V m)) atTop
      (𝓝 ((coin half).real (Says M y))) := by
    rw [← hU]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hV)
  refine ⟨fun h => (hlim.eventually_const_lt h).exists, fun ⟨m, h⟩ => h.trans_le ?_⟩
  rw [← hU]
  exact measureReal_mono (subset_iUnion V m)

#print axioms Describability.RandomJudge.says_lt_iff

/-- In the paper: Section 4.5, random judge, sure verification: with a gap randomness adds nothing
to Theorem 1 either. -/
theorem gapSurely_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (H : Set (ℕ → α)) :
    GapSurely a b H ↔ SurelyVerifiableN H := by
  classical
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨fun l => decide (a < (coin half).real {r | ∃ t ≤ l.length, M r (l.take t) = true}),
      fun y => ?_⟩
    have key := says_lt_iff (M := M) (y := y)
      (V := fun m => {r | ∃ t ≤ m, M r (prefN y t) = true})
      (fun m m' hm r ⟨t, ht, h⟩ => ⟨t, ht.trans hm, h⟩)
      (by ext r
          simp only [mem_iUnion, mem_ofPred_eq, Says]
          exact ⟨fun ⟨_, t, _, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨t, t, le_rfl, h⟩⟩) a
    have e : ∀ m, {r | ∃ t ≤ (prefN y m).length, M r ((prefN y m).take t) = true} =
        {r | ∃ t ≤ m, M r (prefN y t) = true} := by
      intro m; ext r
      simp only [mem_ofPred_eq, length_prefN]
      exact exists_congr fun t => and_congr_right fun ht => by rw [take_prefN y ht]
    simp only [decide_eq_true_eq, e, ← key]
    refine ⟨fun hy => hab.trans_le ((h y).1 hy), fun hy => ?_⟩
    by_contra hn
    exact absurd hy (not_lt.2 ((h y).2 hn))
  · rintro ⟨M, h⟩
    refine ⟨fun _ => M, fun l => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · by_cases hl : M l = true <;> simp [hl]
    · have : Says (fun _ : Cantor => M) y = univ := eq_univ_of_forall fun _ => (h y).1 hy
      rw [this, probReal_univ]; exact hb
    · have : Says (fun _ : Cantor => M) y = ∅ :=
        eq_empty_of_forall_notMem fun _ => mt (h y).2 hy
      rw [this, measureReal_empty]; exact ha

#print axioms Describability.RandomJudge.gapSurely_iff

/-- In the paper: Section 4.5, random judge, sure verification, effective form. -/
theorem effGapSurely_iff [Primcodable α] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (H : Set (ℕ → α)) : EffGapSurely a b H ↔ EffSurelyVerifiableN H := by
  constructor
  · rintro ⟨M, ⟨D, hDc, hD⟩, h⟩
    obtain ⟨m, n, h1, h2⟩ := exists_threshold ha hab
    let D' : List α → Bool → List Bool → Bool := fun l b w => D l (!b) w
    have hD'c : Computable fun p : List α × Bool × List Bool => D' p.1 p.2.1 p.2.2 := by
      have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
      exact (hDc.comp (Computable.pair Computable.fst (Computable.pair
        (hnot.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd)))).of_eq fun _ => rfl
    refine ⟨fun l => decide (m * 2 ^ l.length <
      (allLists l.length).countP (noB D' 0 l) * (n + 1)), ?_, fun y => ?_⟩
    · have hl : Primrec fun l : List α => l.length := Primrec.list_length
      have hpow : Primrec fun l : List α => 2 ^ l.length := by
        have : Primrec fun n : ℕ => 2 ^ n :=
          (Primrec.nat_rec₁ (f := fun _ IH => IH * 2) 1
            (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n => by
              induction n with
              | zero => rfl
              | succ n ih => simp only [pow_succ]; rw [← ih]
        exact this.comp hl
      have hc : Computable fun l : List α => (allLists l.length).countP (noB D' 0 l) :=
        computable_list_countP (f := fun l : List α => allLists l.length)
          (p := fun l w => noB D' 0 l w) (primrec_allLists.comp hl).to_comp
          (((computable_noB hD'c).comp ((Primrec.pair (Primrec.const 0) Primrec.fst).to_comp)
            Computable.snd).of_eq fun _ => rfl)
      exact (Primrec.nat_lt.decide.to_comp.comp
        (Primrec.nat_mul.comp (Primrec.const m) hpow).to_comp
        (Primrec.nat_mul.to_comp.comp hc (Computable.const (n + 1)))).of_eq fun _ => rfl
    · have key := says_lt_iff (M := M) (y := y)
        (V := fun k => {r | noB D' 0 (prefN y k) (pref r k) = true})
        (fun k k' hk r hr => by
          obtain ⟨t, h1, h2, j, h3, h4⟩ := (noB_pref D' 0 y r k k).1 hr
          exact (noB_pref D' 0 y r k' k').2 ⟨t, h1, h2.trans hk, j, h3.trans hk, h4⟩)
        (by ext r
            simp only [mem_iUnion, mem_ofPred_eq, Says, noB_pref]
            constructor
            · rintro ⟨_, t, -, -, j, -, hj⟩
              exact ⟨t, (hD _ _ _).2 ⟨j, hj⟩⟩
            · rintro ⟨t, ht⟩
              obtain ⟨j, hj⟩ := (hD _ _ _).1 ht
              exact ⟨max t j, t, Nat.zero_le _, le_max_left _ _, j, le_max_right _ _, hj⟩)
        ((m : ℝ) / (n + 1))
      have e : ∀ k, decide (m * 2 ^ (prefN y k).length <
          (allLists (prefN y k).length).countP (noB D' 0 (prefN y k)) * (n + 1)) = true ↔
          (m : ℝ) / (n + 1) <
            (coin half).real {r | noB D' 0 (prefN y k) (pref r k) = true} := by
        intro k
        rw [coin_count, decide_eq_true_eq, length_prefN, inv_pow, ← div_eq_mul_inv,
          div_lt_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast Iff.rfl
      simp only [e, ← key]
      refine ⟨fun hy => h2.trans_le ((h y).1 hy), fun hy => ?_⟩
      by_contra hn
      exact absurd hy (not_lt.2 (((h y).2 hn).trans h1))
  · rintro ⟨M, hMc, h⟩
    refine ⟨fun _ => M, effJudge_of_word (J := fun _ => M) (hMc.comp Computable.snd), fun y =>
      ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · have : Says (fun _ : Cantor => M) y = univ := eq_univ_of_forall fun _ => (h y).1 hy
      rw [this, probReal_univ]; exact hb
    · have : Says (fun _ : Cantor => M) y = ∅ :=
        eq_empty_of_forall_notMem fun _ => mt (h y).2 hy
      rw [this, measureReal_empty]; exact ha

#print axioms Describability.RandomJudge.effGapSurely_iff

end Sure

/-! ## The hypothesis "the respondent is not a machine" -/

section NotK

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem notK_not_limit : ¬ LimitVerifiableN (Kᶜ : Set Cantor) := fun h =>
  int_thm2 ((intLimitVerifiable_iff _).2 h)

#print axioms Describability.RandomJudge.notK_not_limit

/-- In the paper: Theorem 2 for the judge that uses randomness, strongest form: for no random judge
(computable or not, on any probability space) and no a < b does the judge settle on "yes" with
probability at least b on every non-machine and at most a on every machine. -/
theorem notK_no_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : Ω → List Bool → Bool} (hM : MeasurableJudge M) {a b : ℝ} (hab : a < b) :
    ¬ ((∀ ω : Cantor, ¬ Computable ω → b ≤ μ.real (Settles M ω)) ∧
      ∀ ω : Cantor, Computable ω → μ.real (Settles M ω) ≤ a) := fun ⟨h1, h0⟩ =>
  notK_not_limit (limitVerifiable_of_gap μ hM hab (fun ω hω => h1 ω hω)
    fun ω hω => h0 ω (not_not.1 hω))

#print axioms Describability.RandomJudge.notK_no_gap

/-- In the paper: Theorem 2 for the judge that uses randomness, without a gap: no threshold c
separates the machines (probability at most c) from the non-machines (probability above c). -/
theorem notK_no_cutpoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : Ω → List Bool → Bool} (hM : MeasurableJudge M) (c : ℝ) :
    ¬ ∀ ω : Cantor, c < μ.real (Settles M ω) ↔ ¬ Computable ω := fun h => by
  have e : {ω : Cantor | c < μ.real (Settles M ω)} = Kᶜ := by ext ω; exact h ω
  exact notK_not_limit (e ▸ cutpoint_limitVerifiable μ hM c)

#print axioms Describability.RandomJudge.notK_no_cutpoint

/-- In the paper: Section 4.5, random judge, exact answer for ¬K, arbitrary judges: two-sided
p-verification of "the respondent is not a machine" is possible exactly for p ≤ 1/2 (where it says
nothing, `twoSided_trivial`). -/
theorem twoSided_notK_iff {p : ℝ} : TwoSided p (Kᶜ : Set Cantor) ↔ p ≤ 1 / 2 := by
  refine ⟨fun ⟨M, hM, h⟩ => ?_, fun hp => (twoSided_trivial hp _).gap⟩
  by_contra hp
  exact notK_no_gap (coin half) hM (show 1 - p < p by linarith)
    ⟨fun ω hω => (h ω).1 hω, fun ω hω => (h ω).2 (not_not.2 hω)⟩

#print axioms Describability.RandomJudge.twoSided_notK_iff

/-- In the paper: Section 4.5, random judge, exact answer for ¬K, computable judges: the same
threshold. -/
theorem effTwoSided_notK_iff {p : ℝ} : EffTwoSided p (Kᶜ : Set Cantor) ↔ p ≤ 1 / 2 :=
  ⟨fun h => twoSided_notK_iff.1 h.gap, fun hp => twoSided_trivial hp _⟩

#print axioms Describability.RandomJudge.effTwoSided_notK_iff

/-- In the paper: Section 4.5, random judge, one-sided error: ¬K is one-sidedly p-verifiable for no
p > 0, by no judge. -/
theorem oneSided_notK {p : ℝ} (hp : 0 < p) : ¬ OneSided p (Kᶜ : Set Cantor) := fun ⟨_, hM, h⟩ =>
  notK_no_gap (coin half) hM hp
    ⟨fun ω hω => (h ω).1 hω, fun ω hω => (h ω).2 (not_not.2 hω)⟩

#print axioms Describability.RandomJudge.oneSided_notK

end NotK

/-! ## Verification with probability 1 -/

section AlmostSure

variable {α : Type*}

/-- H consists exactly of the behaviours on which the judge settles on "yes" with probability 1.
(Outside H the probability is below 1, but no bound is required.) -/
def AlmostSureVerifiable (H : Set (ℕ → α)) : Prop :=
  ∃ M : Cantor → List α → Bool, MeasurableJudge M ∧
    ∀ y, y ∈ H ↔ (coin half).real (Settles M y) = 1

/-- The effective version of `AlmostSureVerifiable`. -/
def EffAlmostSureVerifiable [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ M : Cantor → List α → Bool, EffJudge M ∧ ∀ y, y ∈ H ↔ (coin half).real (Settles M y) = 1

/-- The judge picks the number e with probability 2^-(e+1) (the place of the first "true" among its
coin tosses) and follows the method V e. -/
def pickJudge (V : ℕ → List α → Bool) (w : List Bool) (l : List α) : Bool :=
  decide (w.idxOf true < w.length) && V (w.idxOf true) l

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem idxOf_pref {r : Cantor} {e n : ℕ} (hr : r e = true) (h0 : ∀ j < e, r j = false)
    (hn : e < n) : (pref r n).idxOf true = e := by
  have hlt : e < (pref r n).length := by rwa [length_pref]
  have hge : (pref r n)[e] = true := by rw [getElem_pref]; exact hr
  have hmem : true ∈ pref r n := hge ▸ List.getElem_mem hlt
  have h1 := List.idxOf_lt_length_iff.2 hmem
  have h2 : (pref r n)[(pref r n).idxOf true] = true := List.getElem_idxOf h1
  rw [getElem_pref] at h2
  apply le_antisymm
  · by_contra hlt'
    push Not at hlt'
    have := List.not_of_lt_findIdx (xs := pref r n) (p := (· == true)) (i := e) hlt'
    simp [hge] at this
  · by_contra hlt'
    push Not at hlt'
    rw [h0 _ hlt'] at h2
    exact Bool.noConfusion h2

#print axioms Describability.RandomJudge.idxOf_pref

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem pick_settles (V : ℕ → List α → Bool) (y : ℕ → α) :
    (coin half).real (Settles (fun r l => pickJudge V (pref r l.length) l) y) = 1 ↔
      ∀ e, ∃ s, ∀ t ≥ s, V e (prefN y t) = true := by
  set S := Settles (fun r l => pickJudge V (pref r l.length) l) y
  have key : ∀ (r : Cantor) (e : ℕ), r e = true → (∀ j < e, r j = false) →
      (r ∈ S ↔ ∃ s, ∀ t ≥ s, V e (prefN y t) = true) := by
    intro r e hr h0
    have hv : ∀ t > e, pickJudge V (pref r (prefN y t).length) (prefN y t) = V e (prefN y t) := by
      intro t ht
      rw [length_prefN, pickJudge, idxOf_pref hr h0 ht, length_pref]
      simp [show e < t from ht]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨max s (e + 1), fun t ht => by
        rw [← hv t (by omega)]; exact hs t (by omega)⟩
    · rintro ⟨s, hs⟩
      exact ⟨max s (e + 1), fun t ht => by
        show pickJudge V _ _ = true
        rw [hv t (by omega)]; exact hs t (by omega)⟩
  constructor
  · intro h e
    by_contra hne
    let σ : List Bool := List.replicate e false ++ [true]
    have hσ : σ.length = e + 1 := by simp [σ]
    have hsub : cyl σ ⊆ Sᶜ := by
      intro r hr
      simp only [cyl, mem_ofPred_eq, hσ] at hr
      have hget : ∀ j < e + 1, r j = σ.getD j false := fun j hj => by
        rw [← hr, getD_pref r hj]
      have h1 : r e = true := by rw [hget e (by omega)]; simp [σ]
      have h2 : ∀ j < e, r j = false := fun j hj => by
        rw [hget j (by omega)]
        simp [σ, List.getD_eq_getElem?_getD, List.getElem?_append, hj]
      exact fun hrS => hne ((key r e h1 h2).1 hrS)
    have hS : (coin half) Sᶜ = 0 ∨ True := Or.inr trivial
    have h1 : 1 = (coin half) S := by
      have := congrArg ENNReal.ofReal h
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one,
        eq_comm] at this
    have h2 : (coin half) S + (coin half) (cyl σ) ≤ 1 := by
      rw [← measure_union (Set.disjoint_left.2 fun r hr hr' => hsub hr' hr) (measurableSet_cyl σ)]
      exact prob_le_one
    rw [← h1, coin_half_cyl] at h2
    have h3 : (0 : ℝ≥0∞) < 2⁻¹ ^ σ.length := ENNReal.pow_pos (by simp) _
    have : (1 : ℝ≥0∞) < 1 + 2⁻¹ ^ σ.length := ENNReal.lt_add_right ENNReal.one_ne_top h3.ne'
    exact absurd h2 (not_le.2 this)
  · intro h
    have hnull : (coin half) Sᶜ = 0 := by
      refine measure_mono_null ?_ (coin_half_singleton fun _ => false)
      intro r hr
      by_contra hne
      have hex : ∃ e, r e = true := by
        by_contra hall
        push Not at hall
        exact hne (funext fun j => by simpa using hall j)
      classical
      exact hr ((key r (Nat.find hex) (Nat.find_spec hex) fun j hj => by
        simpa using Nat.find_min hex hj).2 (h _))
    have hae : S =ᵐ[coin half] univ := by
      rw [ae_eq_univ]; exact hnull
    rw [measureReal_congr hae, probReal_univ]

#print axioms Describability.RandomJudge.pick_settles

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem effJudge_pick [Primcodable α] {V : ℕ → List α → Bool} (hV : Computable₂ V) :
    EffJudge fun r l => pickJudge V (pref r l.length) l := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hi : Primrec fun p : List Bool × List α => p.1.idxOf true :=
    Primrec.list_idxOf.comp (Primrec.const true) Primrec.fst
  have h1 : Computable fun p : List Bool × List α => decide (p.1.idxOf true < p.1.length) :=
    (Primrec.nat_lt.decide.comp hi (Primrec.list_length.comp Primrec.fst)).to_comp
  exact effJudge_of_word (hand.comp h1 (hV.comp hi.to_comp Computable.snd))

#print axioms Describability.RandomJudge.effJudge_pick

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem measureReal_eq_one_iff {S : Set Cantor} : (coin half).real S = 1 ↔
    ∀ k : ℕ, (k : ℝ) / (k + 1) < (coin half).real S := by
  constructor
  · intro h k
    rw [h, div_lt_one (by positivity)]
    linarith
  · intro h
    refine le_antisymm measureReal_le_one ?_
    refine le_of_tendsto' (tendsto_natCast_div_add_atTop (1 : ℝ)) fun k => (h k).le

#print axioms Describability.RandomJudge.measureReal_eq_one_iff

/-- In the paper: Section 4.5, random judge, verification with probability 1, arbitrary judges: the
hypotheses so verified are exactly the countable intersections of hypotheses verifiable in the
limit (boldface Π⁰₃). -/
theorem almostSure_iff (H : Set (ℕ → α)) : AlmostSureVerifiable H ↔
    ∃ A : ℕ → Set (ℕ → α), (∀ e, LimitVerifiableN (A e)) ∧ H = ⋂ e, A e := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨fun k => {y | (k : ℝ) / (k + 1) < (coin half).real (Settles M y)},
      fun k => cutpoint_limitVerifiable _ hM _, ?_⟩
    ext y
    rw [h, measureReal_eq_one_iff, mem_iInter]
    rfl
  · rintro ⟨A, hA, rfl⟩
    choose V hV using hA
    refine ⟨fun r l => pickJudge V (pref r l.length) l, fun l =>
      (isOpen_pref l.length fun w => pickJudge V w l = true).measurableSet, fun y => ?_⟩
    rw [pick_settles, mem_iInter]
    exact forall_congr' fun e => hV e y

#print axioms Describability.RandomJudge.almostSure_iff

/-- In the paper: Section 4.5, random judge, verification with probability 1, computable judges: H
is so verified exactly if it is the intersection of a computable sequence of hypotheses verifiable
in the limit (lightface Π⁰₃). -/
theorem effAlmostSure_iff [Primcodable α] (H : Set (ℕ → α)) : EffAlmostSureVerifiable H ↔
    ∃ V : ℕ → List α → Bool, Computable₂ V ∧
      ∀ y, y ∈ H ↔ ∀ e, ∃ s, ∀ t ≥ s, V e (prefN y t) = true := by
  constructor
  · rintro ⟨M, hM, h⟩
    obtain ⟨V, hV, hs⟩ := cutpoint_eff hM
    refine ⟨fun k => V (k, k), hV.comp (Computable.pair Computable.fst Computable.fst)
      Computable.snd, fun y => ?_⟩
    rw [h, measureReal_eq_one_iff]
    exact forall_congr' fun k => hs k k y
  · rintro ⟨V, hV, h⟩
    exact ⟨_, effJudge_pick hV, fun y => by rw [h, pick_settles]⟩

#print axioms Describability.RandomJudge.effAlmostSure_iff

open Nat.Partrec (Code)

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem computable_iff_code (ω : Cantor) :
    Computable ω ↔ ∃ c : Code, ∀ n, Encodable.encode (ω n) ∈ c.eval n := by
  constructor
  · intro h
    have h1 : Nat.Partrec fun n => (Part.some (Encodable.encode (ω n)) : Part ℕ) :=
      Partrec.nat_iff.1 (Computable.encode.comp h).partrec
    obtain ⟨c, hc⟩ := Code.exists_code.1 h1
    exact ⟨c, fun n => by rw [hc]; exact Part.mem_some _⟩
  · rintro ⟨c, hc⟩
    have h1 : Computable fun n => Encodable.encode (ω n) := by
      have : Partrec fun n => c.eval n := Partrec.nat_iff.2 (Code.exists_code.2 ⟨c, rfl⟩)
      exact this.of_eq fun n => Part.eq_some_iff.2 (hc n)
    refine ((Primrec.eq (α := ℕ)).decide.to_comp.comp h1 (Computable.const 1)).of_eq fun n => ?_
    cases ω n <;> rfl

#print axioms Describability.RandomJudge.computable_iff_code

/-- The program e has not been seen to agree with l at the place n. -/
def differB (e n : ℕ) (l : List Bool) : Bool :=
  !(decide (n < l.length) && decide (Code.evaln l.length (Denumerable.ofNat Code e) n =
    some (Encodable.encode (l.getD n false))))

/-- In the paper: Section 4.5, random judge: what becomes possible. There is a *computable* judge
with coin tosses that settles on "yes" with probability 1 exactly on the respondents that are not
machines.

The judge picks a program e at random and verifies in the limit that the answers differ from what e
computes. On the machine e the probability of settling is therefore below 1, but by an amount that
depends on e and has no positive lower bound (`notK_no_gap`). -/
theorem almostSure_notK : EffAlmostSureVerifiable (Kᶜ : Set Cantor) := by
  rw [effAlmostSure_iff]
  refine ⟨fun e => sigmaM (differB e), computable_sigmaM (R := differB) ?_, fun ω => ?_⟩
  · have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    have hnot : Primrec (fun b : Bool => !b) := Primrec.dom_bool _
    have hl : Primrec fun p : ℕ × ℕ × List Bool => p.2.2.length :=
      Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
    have hn : Primrec fun p : ℕ × ℕ × List Bool => p.2.1 := Primrec.fst.comp Primrec.snd
    have h1 : Primrec fun p : ℕ × ℕ × List Bool => Code.evaln p.2.2.length
        (Denumerable.ofNat Code p.1) p.2.1 :=
      Code.primrec_evaln.comp (Primrec.pair (Primrec.pair hl
        ((Primrec.ofNat Code).comp Primrec.fst)) hn)
    have h2 : Primrec fun p : ℕ × ℕ × List Bool =>
        some (Encodable.encode (p.2.2.getD p.2.1 false)) :=
      Primrec.option_some.comp (Primrec.encode.comp ((Primrec.list_getD false).comp
        (Primrec.snd.comp Primrec.snd) hn))
    exact (hnot.comp (hand.comp (Primrec.nat_lt.decide.comp hn hl)
      (Primrec.eq.decide.comp h1 h2))).to_comp
  · simp only [sigmaM_spec]
    have hd : ∀ e n, (∀ m, differB e n (prefN ω m) = true) ↔
        Encodable.encode (ω n) ∉ (Denumerable.ofNat Code e).eval n := by
      intro e n
      rw [← not_iff_not]
      push Not
      simp only [differB, length_prefN, ne_eq, Bool.not_eq_true', Bool.not_eq_false,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m, h1, h2⟩
        rw [getD_prefN ω false h1] at h2
        exact Code.evaln_sound h2
      · intro h
        obtain ⟨k, hk⟩ := Code.evaln_complete.1 h
        refine ⟨max k (n + 1), by omega, ?_⟩
        rw [getD_prefN ω false (by omega)]
        exact Code.evaln_mono (le_max_left _ _) hk
    simp only [hd]
    show ¬ Computable ω ↔ _
    rw [computable_iff_code]
    push Not
    exact ⟨fun h e => h _, fun h c => by simpa using h (Encodable.encode c)⟩

#print axioms Describability.RandomJudge.almostSure_notK

end AlmostSure

/-! ## Theorems 9, 10 and 14 for the random judge -/

section Thm9

open Nat.Partrec (Code)

/-- In the paper: Theorem 9 for the judge that uses randomness: if a computable judge with coin
tosses p-verifies a nonempty hypothesis that contains no machine, with p > 1/2, then the hypothesis
has the cardinality of the continuum. -/
theorem random_thm9 {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) {H : Set Cantor}
    (hH : EffTwoSided p H) (hne : H.Nonempty) (hK : ExcludesMachines H) :
    Cardinal.mk H = Cardinal.continuum :=
  thm9_limit ((effTwoSided_iff hp hp1 H).1 hH) hne hK

#print axioms Describability.RandomJudge.random_thm9

/-- In the paper: Theorem 9 for the judge that uses randomness, one-sided error, any p > 0. -/
theorem random_thm9_oneSided {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {H : Set Cantor}
    (hH : EffOneSided p H) (hne : H.Nonempty) (hK : ExcludesMachines H) :
    Cardinal.mk H = Cardinal.continuum :=
  thm9_limit ((effOneSided_iff hp hp1 H).1 hH) hne hK

#print axioms Describability.RandomJudge.random_thm9_oneSided

/-- In the paper: Corollary 10 (KK_f), singleton case, for the judge that uses randomness: {χ} with
χ not computable is not p-verifiable. -/
theorem random_cor10_singleton {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (χ : Cantor)
    (hχ : ¬ Computable χ) : ¬ EffTwoSided p ({χ} : Set Cantor) := fun h =>
  (cor10_singleton χ hχ).1 ((effTwoSided_iff hp hp1 _).1 h)

#print axioms Describability.RandomJudge.random_cor10_singleton

/-- In the paper: Theorem 9 for the judge that uses randomness, sharpness of p > 1/2: for p ≤ 1/2
even a hypothesis {χ} with χ not computable is (trivially) p-verifiable. -/
theorem thm9_fails_half {p : ℝ} (hp : p ≤ 1 / 2) : ∃ H : Set Cantor, EffTwoSided p H ∧
    H.Nonempty ∧ ExcludesMachines H ∧ Cardinal.mk H = 1 := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Cantor, ¬ Computable χ := by
    by_contra h
    push Not at h
    exact not_countable_of_isOpen univ isOpen_univ univ_nonempty
      (countable_K.mono fun ω _ => h ω)
  exact ⟨{χ}, twoSided_trivial hp _, singleton_nonempty χ, fun ω hω => by rwa [hω],
    Cardinal.mk_singleton χ⟩

#print axioms Describability.RandomJudge.thm9_fails_half

/-- The halting problem as a behaviour: does the program e halt on input 0? -/
noncomputable def haltSeq : Cantor := fun e =>
  open Classical in decide ((Denumerable.ofNat Code e).eval 0).Dom

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
theorem haltSeq_not_computable : ¬ Computable haltSeq := by
  classical
  intro h
  refine ComputablePred.halting_problem 0 ?_
  refine ComputablePred.computable_iff.2 ⟨fun c => haltSeq (Encodable.encode c),
    h.comp Computable.encode, ?_⟩
  funext c
  simp [haltSeq]

#print axioms Describability.RandomJudge.haltSeq_not_computable

/-- In the paper: Theorem 9 for the judge that uses randomness: it fails for verification with
probability 1. The one-element hypothesis "the respondent answers the halting problem correctly" is
verified with probability 1 by a computable judge: it picks a program at random and checks in the
limit the answer given about it. -/
theorem thm9_fails_almostSure : ∃ χ : Cantor, ¬ Computable χ ∧
    EffAlmostSureVerifiable ({χ} : Set Cantor) := by
  classical
  refine ⟨haltSeq, haltSeq_not_computable, (effAlmostSure_iff _).2
    ⟨fun e l => decide (l.getD e false =
      (Code.evaln l.length (Denumerable.ofNat Code e) 0).isSome), ?_, fun ω => ?_⟩⟩
  · have h1 : Primrec fun p : ℕ × List Bool => Code.evaln p.2.length
        (Denumerable.ofNat Code p.1) 0 :=
      Code.primrec_evaln.comp (Primrec.pair (Primrec.pair (Primrec.list_length.comp Primrec.snd)
        ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0))
    exact (Primrec.eq.decide.comp ((Primrec.list_getD false).comp Primrec.snd Primrec.fst)
      (Primrec.option_isSome.comp h1)).to_comp
  · have hstab : ∀ e, ∃ s, ∀ t ≥ s,
        (Code.evaln t (Denumerable.ofNat Code e) 0).isSome = haltSeq e := by
      intro e
      by_cases hd : ((Denumerable.ofNat Code e).eval 0).Dom
      · obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem hd)
        refine ⟨k, fun t ht => ?_⟩
        rw [Option.mem_def.1 (Code.evaln_mono ht hk)]
        simp [haltSeq, hd]
      · refine ⟨0, fun t _ => ?_⟩
        have : Code.evaln t (Denumerable.ofNat Code e) 0 = none := by
          by_contra hne
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
          exact hd (Part.dom_iff_mem.2 ⟨v, Code.evaln_sound hv⟩)
        simp [haltSeq, hd, this]
    rw [mem_singleton_iff]
    constructor
    · rintro rfl e
      obtain ⟨s, hs⟩ := hstab e
      refine ⟨max s (e + 1), fun t ht => ?_⟩
      rw [decide_eq_true_eq, length_prefN, getD_prefN _ false (by omega), hs t (by omega)]
    · intro h
      funext e
      obtain ⟨s, hs⟩ := hstab e
      obtain ⟨s', hs'⟩ := h e
      have := hs' (max (max s s') (e + 1)) (by omega)
      rwa [decide_eq_true_eq, length_prefN, getD_prefN _ false (by omega), hs _ (by omega)] at this

#print axioms Describability.RandomJudge.thm9_fails_almostSure

-- Auxiliary lemma for the random judge; no separate counterpart in the paper (formalization tool).
/-- Effectively surely refutable hypotheses are effectively verifiable in the limit. -/
theorem effLimit_of_effRefutable {α : Type*} [Primcodable α] {H : Set (ℕ → α)}
    (h : EffSurelyRefutableN H) : EffLimitVerifiableN H := by
  obtain ⟨M, hM, h⟩ := h
  have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
  refine ⟨sigmaM fun _ l => !M l, (computable_sigmaM (β := Unit) (R := fun _ _ l => !M l)
    (hnot.comp (hM.comp (Computable.snd.comp Computable.snd)))).comp (Computable.const ())
      Computable.id, fun y => ?_⟩
  rw [sigmaM_spec, ← not_iff_not, h]
  simp

#print axioms Describability.RandomJudge.effLimit_of_effRefutable

/-- In the paper: Theorem 14 (with its converse) for the judge that uses randomness: with p > 1/2
the certifiable functions are still exactly the hyperarithmetic ones. -/
theorem random_thm14_iff {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffTwoSided p H := by
  simp only [effTwoSided_iff hp hp1]
  constructor
  · intro hf
    obtain ⟨Φ, H, h1, h2⟩ := thm14_iff.1 hf
    exact ⟨Φ, H, h1, effLimit_of_effRefutable h2⟩
  · rintro ⟨Φ, H, h1, h2⟩
    by_contra hf
    exact thm14b_special hf ⟨Φ, H, h1, Or.inr h2⟩

#print axioms Describability.RandomJudge.random_thm14_iff

end Thm9

end Describability.RandomJudge
