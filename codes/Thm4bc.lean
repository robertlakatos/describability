import Describability.FiniteRes
import Describability.Prop13

/-!
# Theorem 4, part (b), and the second half of part (c)

In the paper: Theorem 4: "(b) If a machine that uses randomness produces a sequence with positive
probability, then that sequence is computable. (c) […] a machine that uses randomness realizes
KK_f with probability 0." Part (b) is a theorem of de Leeuw, Moore, Shannon and Shapiro (1956),
and of Sacks (1963); the paper cites it.

**Formalization.**
* *Machine that uses randomness:* a computable oracle functional `Φ : List Bool → ℕ → Option ℕ`
  (the same use-principle description as in Theorem 14, `Outputs`), whose oracle is the bits
  r ∈ {0,1}^ℕ of a fair coin. The machine produces the sequence x with the random bits r if
  Φ^r(n) = x(n) for every n (`Produces`).
* *Probability:* the law of the fair coin (`coin half`, the measure used in Theorem 4(a)).

**Proof (Sacks's "majority vote").** If E = {r : Φ^r = x} has positive measure, then there is a
cylinder [σ] in which the relative measure of E is greater than 1/2 (`exists_dense_cyl`; from
outer regularity and decomposition into cylinders). Then x(n) is the unique v for which the
measure of {r ∈ [σ] : Φ^r(n) = v} exceeds half the measure of [σ]. This measure is approximated
from below by counting finitely many words, so v can be found by search.
-/

open MeasureTheory Set Filter Topology PiNat
open scoped ENNReal

namespace Describability.CantorSpace

/-! ## Computable counting -/

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem rec_countP {β : Type*} (l : List β) (p : β → Bool) (d : β) :
    ∀ n ≤ l.length,
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + (p (l.getD y d)).toNat) n
        = (l.take n).countP p
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := rec_countP l p d n (by omega)
    have hlt : n < l.length := by omega
    simp only at ih ⊢
    rw [ih, List.take_add_one, List.countP_append, List.getElem?_eq_getElem hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      Option.toList_some]
    cases h : p l[n] <;> simp [h]

#print axioms Describability.CantorSpace.rec_countP

/-- Mathlib's `Computable` library has no `list_countP`; we obtain it from `Computable.nat_rec`. -/
theorem computable_list_countP {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).countP (p a) := by
  have hadd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have htn : Computable (fun b : Bool => b.toNat) := (Primrec.dom_bool _).to_comp
  have hget : Computable₂ (fun (l : List β) (n : ℕ) => l.getD n default) :=
    (Primrec.list_getD default).to_comp
  have hh : Computable₂ fun (a : α) (q : ℕ × ℕ) =>
      q.2 + (p a ((f a).getD q.1 default)).toNat :=
    (hadd.comp (Computable.snd.comp Computable.snd)
      (htn.comp (hp.comp Computable.fst
        (hget.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))))).to₂
  refine (Computable.nat_rec (f := fun a => (f a).length) (g := fun _ => 0)
    (Computable.list_length.comp hf) (Computable.const 0) hh).of_eq fun a => ?_
  rw [rec_countP (f a) (p a) default _ le_rfl, List.take_length]

#print axioms Describability.CantorSpace.computable_list_countP

/-! ## Machine that uses randomness -/

variable (Φ : List Bool → ℕ → Option ℕ)

/-- The machine Φ produces the sequence x with the random bits r: Φ^r(n) = x(n) for every n. -/
def Produces (x : ℕ → ℕ) : Set Cantor := {r | ∀ n, Outputs Φ r n (x n)}

/-- Output read from an initial segment: on some initial segment of the word l, Φ is first
defined on the query n, and its value is v. -/
def outAt (l : List Bool) (n v : ℕ) : Bool :=
  (List.range (l.length + 1)).any fun L => decide (Φ (l.take L) n = some v) &&
    (List.range L).all fun L' => decide (Φ (l.take L') n = none)

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem outAt_pref (r : Cantor) (L n v : ℕ) :
    outAt Φ (pref r L) n v = true ↔
      ∃ L' ≤ L, Φ (pref r L') n = some v ∧ ∀ L'' < L', Φ (pref r L'') n = none := by
  simp only [outAt, List.any_eq_true, List.mem_range, length_pref, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨L', hL', h1, h2⟩
    refine ⟨L', by omega, by rwa [take_pref r (by omega)] at h1, fun L'' hL'' => ?_⟩
    have := h2 L'' hL''
    rwa [take_pref r (by omega)] at this
  · rintro ⟨L', hL', h1, h2⟩
    refine ⟨L', by omega, by rwa [take_pref r hL'], fun L'' hL'' => ?_⟩
    rw [take_pref r (by omega)]
    exact h2 L'' hL''

#print axioms Describability.CantorSpace.outAt_pref

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem outputs_iff_outAt (r : Cantor) (n v : ℕ) :
    Outputs Φ r n v ↔ ∃ L, outAt Φ (pref r L) n v = true := by
  simp only [outAt_pref]
  unfold Outputs
  constructor
  · rintro ⟨L, h1, h2⟩
    exact ⟨L, L, le_rfl, h1, h2⟩
  · rintro ⟨_, L, -, h1, h2⟩
    exact ⟨L, h1, h2⟩

#print axioms Describability.CantorSpace.outputs_iff_outAt

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem outAt_mono {r : Cantor} {L L' n v : ℕ} (h : L ≤ L')
    (hL : outAt Φ (pref r L) n v = true) : outAt Φ (pref r L') n v = true := by
  rw [outAt_pref] at hL ⊢
  obtain ⟨a, ha, h1, h2⟩ := hL
  exact ⟨a, ha.trans h, h1, h2⟩

#print axioms Describability.CantorSpace.outAt_mono

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem measurableSet_outputs (n v : ℕ) : MeasurableSet {r : Cantor | Outputs Φ r n v} := by
  have : {r : Cantor | Outputs Φ r n v} = ⋃ L, {r : Cantor | outAt Φ (pref r L) n v = true} := by
    ext r
    simp [outputs_iff_outAt]
  rw [this]
  exact MeasurableSet.iUnion fun L =>
    (isOpen_pref L (fun l => outAt Φ l n v = true)).measurableSet

#print axioms Describability.CantorSpace.measurableSet_outputs

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem measurableSet_produces (x : ℕ → ℕ) : MeasurableSet (Produces Φ x) := by
  have : Produces Φ x = ⋂ n, {r : Cantor | Outputs Φ r n (x n)} := by
    ext r
    simp [Produces]
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_outputs Φ n (x n)

#print axioms Describability.CantorSpace.measurableSet_produces

/-! ## Dense cylinder -/

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem coin_half_cyl (σ : List Bool) : coin half (cyl σ) = 2⁻¹ ^ σ.length := by
  rw [cyl_eq_pi, coin, Measure.infinitePi_pi]
  · simp [ber_half_singleton]
  · intro i _
    exact measurableSet_singleton _

#print axioms Describability.CantorSpace.coin_half_cyl

/-- Density lemma (a weak form of the Lebesgue density theorem): if E has positive measure, then
there is a cylinder [σ] in which the relative measure of E is greater than 1/2. -/
theorem exists_dense_cyl {E : Set Cantor} (hE : MeasurableSet E) (h0 : coin half E ≠ 0) :
    ∃ σ : List Bool, coin half (cyl σ) < 2 * coin half (E ∩ cyl σ) := by
  classical
  by_contra hcon
  push Not at hcon
  have hfin : coin half E ≠ ⊤ := measure_ne_top _ E
  have hlt : coin half E < 2 * coin half E := by
    have := ENNReal.mul_lt_mul_right h0 hfin (show (1 : ℝ≥0∞) < 2 by norm_num)
    simpa [mul_comm] using this
  obtain ⟨U, hEU, hU, hUlt⟩ := Set.exists_isOpen_lt_of_lt E (2 * coin half E) hlt
  let UL : ℕ → Set Cantor := fun L => {r | pref r L ∈ {s : List Bool | cyl s ⊆ U}}
  have hmono : Monotone fun L => E ∩ UL L := by
    intro a b hab r ⟨hr, hra⟩
    refine ⟨hr, ?_⟩
    simp only [UL, mem_ofPred_eq] at hra ⊢
    intro ω hω
    apply hra
    simp only [cyl, mem_ofPred_eq, length_pref] at hω ⊢
    rw [← take_pref ω hab, hω, take_pref r hab]
  have hU_eq : ⋃ L, E ∩ UL L = E := by
    apply Subset.antisymm (iUnion_subset fun L => inter_subset_left)
    intro r hr
    obtain ⟨v, ⟨y, L, rfl⟩, hrv, hvU⟩ :=
      (isTopologicalBasis_cylinders fun _ : ℕ => Bool).exists_subset_of_mem_open (hEU hr) hU
    rw [← mem_cylinder_iff_eq.1 hrv] at hvU
    refine mem_iUnion.2 ⟨L, hr, ?_⟩
    show cyl (pref r L) ⊆ U
    intro ω hω
    apply hvU
    simp only [cyl, mem_ofPred_eq, length_pref] at hω
    show ∀ i, i < L → ω i = r i
    intro i hi
    have := congrArg (fun l => l.getD i false) hω
    rwa [getD_pref ω hi, getD_pref r hi] at this
  have hbound : ∀ L, 2 * coin half (E ∩ UL L) ≤ coin half U := by
    intro L
    have hev := ev_eq L {s : List Bool | cyl s ⊆ U}
    set F := (W L).filter (· ∈ {s : List Bool | cyl s ⊆ U})
    have hd0 := pairwiseDisjoint_cyl L F (Finset.filter_subset _ _)
    have h1 : E ∩ UL L = ⋃ s ∈ F, E ∩ cyl s := by
      simp only [UL]
      rw [hev, inter_iUnion₂]
    have hd : (F : Set (List Bool)).PairwiseDisjoint fun s => E ∩ cyl s :=
      hd0.mono fun s => inter_subset_right
    rw [h1, measure_biUnion_finset hd (fun s _ => hE.inter (measurableSet_cyl s)), Finset.mul_sum]
    calc ∑ s ∈ F, 2 * coin half (E ∩ cyl s) ≤ ∑ s ∈ F, coin half (cyl s) :=
          Finset.sum_le_sum fun s _ => hcon s
      _ = coin half (⋃ s ∈ F, cyl s) :=
          (measure_biUnion_finset hd0 fun s _ => measurableSet_cyl s).symm
      _ ≤ coin half U := measure_mono (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2)
  have : 2 * coin half E ≤ coin half U := by
    rw [← hU_eq, hmono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le hbound
  exact absurd (this.trans_lt hUlt) (lt_irrefl _)

#print axioms Describability.CantorSpace.exists_dense_cyl

/-! ## Counting and measure -/

/-- The number of words of length L extending σ on which Φ gives v to the query n. -/
def cnt (σ : List Bool) (n v L : ℕ) : ℕ :=
  (allLists L).countP fun τ => decide (τ.take σ.length = σ) && outAt Φ τ n v

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem measureReal_cnt (σ : List Bool) (n v L : ℕ) (hL : σ.length ≤ L) :
    (coin half).real (cyl σ ∩ {r | outAt Φ (pref r L) n v = true}) =
      cnt Φ σ n v L * (2⁻¹ : ℝ) ^ L := by
  classical
  have hset : cyl σ ∩ {r | outAt Φ (pref r L) n v = true} =
      {r | pref r L ∈ {τ : List Bool | τ.take σ.length = σ ∧ outAt Φ τ n v = true}} := by
    ext r
    simp only [cyl, mem_inter_iff, mem_ofPred_eq, take_pref r hL]
  rw [hset, measureReal_ev]
  have hc : ∀ s ∈ (W L).filter
      (· ∈ {τ : List Bool | τ.take σ.length = σ ∧ outAt Φ τ n v = true}),
      (coin half).real (cyl s) = (2⁻¹ : ℝ) ^ L := by
    intro s hs
    rw [measureReal_def, coin_half_cyl, mem_W.1 (Finset.mem_filter.1 hs).1]
    simp
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  simp only [cnt, List.countP_eq_length_filter, W]
  rw [← List.toFinset_card_of_nodup ((nodup_allLists L).filter _), List.toFinset_filter]
  congr 1

#print axioms Describability.CantorSpace.measureReal_cnt

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem key_ineq (c L m : ℕ) :
    (2⁻¹ : ℝ) ^ m < 2 * (c * (2⁻¹ : ℝ) ^ L) ↔ 2 ^ L < 2 * c * 2 ^ m := by
  have hk : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by positivity
  have eL : ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ L * (((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ m)⁻¹) := by
    field_simp
  have eR : 2 * (c * ((2 : ℝ) ^ L)⁻¹) =
      (2 * c * (2 : ℝ) ^ m) * (((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ m)⁻¹) := by
    field_simp
  rw [inv_pow, inv_pow, eL, eR, mul_lt_mul_iff_of_pos_right hk]
  exact_mod_cast Iff.rfl

#print axioms Describability.CantorSpace.key_ineq

/-! ## Computability -/

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem computable_outAt (hΦ : Computable₂ Φ) :
    Computable fun a : List Bool × ℕ × ℕ => outAt Φ a.1 a.2.1 a.2.2 := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have heq : Computable₂ fun (a b : Option ℕ) => decide (a = b) := Primrec.eq.decide.to_comp
  have hΦL : Computable fun b : (List Bool × ℕ × ℕ) × ℕ => Φ (b.1.1.take b.2) b.1.2.1 := by
    have h1 : Computable fun b : (List Bool × ℕ × ℕ) × ℕ => b.1.1.take b.2 :=
      (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to_comp
    have h2 : Computable fun b : (List Bool × ℕ × ℕ) × ℕ => b.1.2.1 :=
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to_comp
    exact (hΦ.comp h1 h2 :)
  have hin : Computable fun c : ((List Bool × ℕ × ℕ) × ℕ) × ℕ =>
      decide (Φ (c.1.1.1.take c.2) c.1.1.2.1 = none) := by
    have h : Computable fun c : ((List Bool × ℕ × ℕ) × ℕ) × ℕ => (c.1.1, c.2) :=
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
    have h' := hΦL.comp h
    exact (heq.comp h' (Computable.const none) :)
  have hall : Computable fun b : (List Bool × ℕ × ℕ) × ℕ =>
      (List.range b.2).all fun L' => decide (Φ (b.1.1.take L') b.1.2.1 = none) :=
    computable_list_all (f := fun b : (List Bool × ℕ × ℕ) × ℕ => List.range b.2)
      (p := fun b L' => decide (Φ (b.1.1.take L') b.1.2.1 = none))
      (Primrec.list_range.comp Primrec.snd).to_comp hin
  have hbody : Computable fun b : (List Bool × ℕ × ℕ) × ℕ =>
      (decide (Φ (b.1.1.take b.2) b.1.2.1 = some b.1.2.2) &&
        (List.range b.2).all fun L' => decide (Φ (b.1.1.take L') b.1.2.1 = none)) := by
    have hv : Computable fun b : (List Bool × ℕ × ℕ) × ℕ => some b.1.2.2 :=
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to_comp
    have hd := heq.comp hΦL hv
    exact (hand.comp hd hall :)
  refine (computable_list_any (f := fun a : List Bool × ℕ × ℕ => List.range (a.1.length + 1))
    (p := fun a L => decide (Φ (a.1.take L) a.2.1 = some a.2.2) &&
        (List.range L).all fun L' => decide (Φ (a.1.take L') a.2.1 = none))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))).to_comp
    hbody).of_eq fun a => rfl

#print axioms Describability.CantorSpace.computable_outAt

-- Auxiliary lemma for Theorem 4(b); no separate counterpart in the paper (formalization tool).
theorem computable_cnt (hΦ : Computable₂ Φ) (σ : List Bool) :
    Computable fun q : ℕ × ℕ × ℕ => cnt Φ σ q.1 q.2.1 q.2.2 := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hd : Computable fun c : (ℕ × ℕ × ℕ) × List Bool => decide (c.2.take σ.length = σ) :=
    (Primrec.eq.decide.comp (Primrec.list_take.comp (Primrec.const σ.length) Primrec.snd)
      (Primrec.const σ)).to_comp
  have hq : Computable fun c : (ℕ × ℕ × ℕ) × List Bool => (c.2, c.1.1, c.1.2.1) :=
    (Primrec.pair Primrec.snd (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).to_comp
  have ho := (computable_outAt Φ hΦ).comp hq
  have hp : Computable fun c : (ℕ × ℕ × ℕ) × List Bool =>
      (decide (c.2.take σ.length = σ) && outAt Φ c.2 c.1.1 c.1.2.1) := (hand.comp hd ho :)
  have hal : Computable fun q : ℕ × ℕ × ℕ => allLists q.2.2 :=
    (primrec_allLists.comp (Primrec.snd.comp Primrec.snd)).to_comp
  exact (computable_list_countP (f := fun q : ℕ × ℕ × ℕ => allLists q.2.2)
    (p := fun q τ => decide (τ.take σ.length = σ) && outAt Φ τ q.1 q.2.1) hal hp).of_eq
    fun q => rfl

#print axioms Describability.CantorSpace.computable_cnt

/-! ## Theorem 4, part (b) -/

/-- In the paper: Theorem 4(b) (de Leeuw–Moore–Shannon–Shapiro, Sacks): if a machine that uses
randomness (a computable oracle functional Φ whose oracle is the bits of a fair coin) produces the
sequence x with positive probability, then x is computable.

Deviation: the paper cites the theorem; here we formalize Sacks's majority-vote proof.
The values of the sequence are natural numbers (x : ℕ → ℕ); the {0,1}-valued case is a special
case of this (`thm4c_prob_zero_bool`). -/
theorem thm4b (hΦ : Computable₂ Φ) (x : ℕ → ℕ) (hpos : coin half (Produces Φ x) ≠ 0) :
    Computable x := by
  classical
  have hE := measurableSet_produces Φ x
  obtain ⟨σ, hσ⟩ := exists_dense_cyl hE hpos
  set E := Produces Φ x
  set m := σ.length
  have hcyl : (coin half).real (cyl σ) = (2⁻¹ : ℝ) ^ m := by
    rw [measureReal_def, coin_half_cyl]
    simp [m]
  have hσr : (coin half).real (cyl σ) < 2 * (coin half).real (E ∩ cyl σ) := by
    rw [measureReal_def, measureReal_def]
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))).2 hσ
    simpa [ENNReal.toReal_mul] using this
  -- soundness: if the condition holds, then v = x n
  have hsound : ∀ n L v, m ≤ L → 2 ^ L < 2 * cnt Φ σ n v L * 2 ^ m → v = x n := by
    intro n L v hL hc
    by_contra hne
    have hF := measureReal_cnt Φ σ n v L hL
    have hdisj : Disjoint (cyl σ ∩ {r | outAt Φ (pref r L) n v = true}) (E ∩ cyl σ) := by
      rw [Set.disjoint_left]
      rintro r ⟨-, hr⟩ ⟨hrE, -⟩
      exact hne (Outputs.unique ((outputs_iff_outAt Φ r n v).2 ⟨L, hr⟩) (hrE n))
    have hu := measureReal_union (μ := coin half) hdisj (hE.inter (measurableSet_cyl σ))
    have hmo := measureReal_mono (μ := coin half)
      (union_subset (inter_subset_left (s := cyl σ)
        (t := {r | outAt Φ (pref r L) n v = true})) (inter_subset_right (s := E) (t := cyl σ)))
    have hFgt : (coin half).real (cyl σ) <
        2 * (coin half).real (cyl σ ∩ {r | outAt Φ (pref r L) n v = true}) := by
      rw [hcyl, hF]
      exact (key_ineq _ _ _).2 hc
    linarith
  -- completeness: for the correct answer the condition holds at some point
  have hcomplete : ∀ n, ∃ L, m ≤ L ∧ 2 ^ L < 2 * cnt Φ σ n (x n) L * 2 ^ m := by
    intro n
    let F : ℕ → Set Cantor := fun L => cyl σ ∩ {r | outAt Φ (pref r L) n (x n) = true}
    have hmonoF : Monotone F := fun a b hab r ⟨h1, h2⟩ => ⟨h1, outAt_mono Φ hab h2⟩
    have hsupF : E ∩ cyl σ ⊆ ⋃ L, F L := by
      rintro r ⟨hrE, hrc⟩
      obtain ⟨L, hL⟩ := (outputs_iff_outAt Φ r n (x n)).1 (hrE n)
      exact mem_iUnion.2 ⟨L, hrc, hL⟩
    have ht := tendsto_measure_iUnion_atTop (μ := coin half) hmonoF
    have ht' : Tendsto (fun L => (coin half).real (F L)) atTop
        (𝓝 ((coin half).real (⋃ L, F L))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
    have hlim : (coin half).real (cyl σ) / 2 < (coin half).real (⋃ L, F L) := by
      have := measureReal_mono (μ := coin half) hsupF
      linarith
    obtain ⟨L, hL1, hL2⟩ := ((ht'.eventually (lt_mem_nhds hlim)).and (eventually_ge_atTop m)).exists
    refine ⟨L, hL2, (key_ineq _ _ _).1 ?_⟩
    have := measureReal_cnt Φ σ n (x n) L hL2
    simp only [F] at hL1
    rw [this] at hL1
    rw [← hcyl]
    linarith
  -- the search
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let good : ℕ → ℕ × ℕ → Bool := fun n q =>
    decide (m ≤ q.1) && decide (2 ^ q.1 < 2 * cnt Φ σ n q.2 q.1 * 2 ^ m)
  let step : ℕ → ℕ → Option ℕ := fun n k =>
    bif good n (Nat.unpair k) then some (Nat.unpair k).2 else none
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hc : Computable fun p : ℕ × (ℕ × ℕ) => cnt Φ σ p.1 p.2.2 p.2.1 := by
    have h : Computable fun p : ℕ × (ℕ × ℕ) => (p.1, p.2.2, p.2.1) :=
      (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))).to_comp
    exact ((computable_cnt Φ hΦ σ).comp h :)
  have h1 : Computable fun p : ℕ × (ℕ × ℕ) => decide (m ≤ p.2.1) :=
    (Primrec.nat_le.decide.comp (Primrec.const m) (Primrec.fst.comp Primrec.snd)).to_comp
  have hl : Computable fun p : ℕ × (ℕ × ℕ) => 2 ^ p.2.1 :=
    (hpow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)).to_comp
  have h2c : Computable fun p : ℕ × (ℕ × ℕ) => 2 * cnt Φ σ p.1 p.2.2 p.2.1 :=
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hc :)
  have hr : Computable fun p : ℕ × (ℕ × ℕ) => 2 * cnt Φ σ p.1 p.2.2 p.2.1 * 2 ^ m :=
    (Primrec.nat_mul.to_comp.comp h2c (Computable.const (2 ^ m)) :)
  have h2 : Computable fun p : ℕ × (ℕ × ℕ) =>
      decide (2 ^ p.2.1 < 2 * cnt Φ σ p.1 p.2.2 p.2.1 * 2 ^ m) :=
    (Primrec.nat_lt.decide.to_comp.comp hl hr :)
  have hgood : Computable fun p : ℕ × (ℕ × ℕ) => good p.1 p.2 := (hand.comp h1 h2 :)
  have hstep : Computable₂ step := by
    have hu : Computable fun p : ℕ × ℕ => (p.1, Nat.unpair p.2) :=
      (Primrec.pair Primrec.fst (Primrec.unpair.comp Primrec.snd)).to_comp
    have hv : Computable fun p : ℕ × ℕ => some (Nat.unpair p.2).2 :=
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).to_comp
    have hg := hgood.comp hu
    exact (Computable.cond hg hv (Computable.const none) :)
  refine Partrec.of_eq_tot (Partrec.rfindOpt hstep) fun n => ?_
  obtain ⟨L, hL1, hL2⟩ := hcomplete n
  have hdom : (Nat.rfindOpt (step n)).Dom :=
    Nat.rfindOpt_dom.2 ⟨Nat.pair L (x n), x n, by simp [step, good, hL1, hL2]⟩
  have hmem := Part.get_mem hdom
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
  have hk' : step n k = some ((Nat.rfindOpt (step n)).get hdom) := Option.mem_def.1 hk
  cases hg : good n (Nat.unpair k) with
  | false => simp [step, hg] at hk'
  | true =>
    simp only [step, hg, Bool.cond_true, Option.some.injEq] at hk'
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have := hsound n _ _ hg.1 hg.2
    rw [← hk', this] at hmem
    exact hmem

#print axioms Describability.CantorSpace.thm4b

/-- Sanity check (not a claim of the paper): the hypothesis of 4(b) is satisfiable, and the theorem
can be reversed. A computable x is produced with probability 1 by the machine that ignores the
randomness. Hence x is computable exactly when some machine that uses randomness produces it with
positive probability. -/
theorem thm4b_converse (x : ℕ → ℕ) (hx : Computable x) :
    ∃ Φ : List Bool → ℕ → Option ℕ, Computable₂ Φ ∧ coin half (Produces Φ x) = 1 := by
  refine ⟨fun _ n => some (x n), ?_, ?_⟩
  · have h1 : Computable fun p : List Bool × ℕ => x p.2 := hx.comp Computable.snd
    have h : Computable fun p : List Bool × ℕ => some (x p.2) := Computable.option_some.comp h1
    exact h
  · have : Produces (fun _ n => some (x n)) x = Set.univ := by
      ext r
      simp only [Produces, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro n
      exact ⟨0, rfl, fun L' h => absurd h (Nat.not_lt_zero _)⟩
    rw [this, measure_univ]

#print axioms Describability.CantorSpace.thm4b_converse

/-! ## Theorem 4, second half of part (c) -/

/-- In the paper: Theorem 4(c), second claim: for a non-computable f, a machine that uses
randomness realizes KK_f (outputting the values of f) with probability 0. According to the paper
this is a consequence of part (b); so is the proof here. -/
theorem thm4c_prob_zero (hΦ : Computable₂ Φ) (f : ℕ → ℕ) (hf : ¬ Computable f) :
    coin half (Produces Φ f) = 0 := by
  by_contra h
  exact hf (thm4b Φ hΦ f h)

#print axioms Describability.CantorSpace.thm4c_prob_zero

/-- In the paper: Theorem 4(c), second claim, for yes–no answers: if χ ∈ {0,1}^ℕ is not computable
(KK_f = {χ}, as in Corollary 10), then a machine that uses randomness produces χ with
probability 0. The machine outputs the answers "false"/"true" as 0/1. -/
theorem thm4c_prob_zero_bool (hΦ : Computable₂ Φ) (χ : Cantor) (hχ : ¬ Computable χ) :
    coin half (Produces Φ fun n => (χ n).toNat) = 0 := by
  apply thm4c_prob_zero Φ hΦ
  intro hc
  apply hχ
  have : Computable fun n => decide ((χ n).toNat = 1) :=
    (Primrec.eq.decide.to_comp).comp hc (Computable.const 1)
  refine this.of_eq fun n => ?_
  cases χ n <;> rfl

#print axioms Describability.CantorSpace.thm4c_prob_zero_bool

/-- In the paper: both claims of Theorem 4(c) together: for a non-computable χ, KK_f = {χ} is not
surely verifiable, and every machine that uses randomness realizes it with probability 0. -/
theorem thm4c (χ : Cantor) (hχ : ¬ Computable χ) :
    ¬ SurelyVerifiable {χ} ∧ ∀ Φ : List Bool → ℕ → Option ℕ, Computable₂ Φ →
      coin half (Produces Φ fun n => (χ n).toNat) = 0 :=
  ⟨thm4c_not_surelyVerifiable χ hχ, fun Φ hΦ => thm4c_prob_zero_bool Φ hΦ χ hχ⟩

#print axioms Describability.CantorSpace.thm4c

end Describability.CantorSpace
