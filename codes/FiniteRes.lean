import Describability.Lemma8
import Describability.Coin

/-!
# Theorem 6: finite resolution

In the paper: Theorem 6: for any law μ, any n ≥ 1 and any ε > 0 there is a computable law μ′
such that the total variation distance between the distributions of the first n observations is
at most ε; hence |μ(A) − μ′(A)| ≤ ε for every event A concerning n observations.

Formalization:
* law: a probability measure on Cantor space (`IsProbabilityMeasure`);
* the distribution of the first n observations: `s ↦ μ(cyl s)` on the words `s` of length n;
* `dTV μ ν n = ½ · Σₛ |μ(cyl s) − ν(cyl s)|` (the defining formula is not visible in the text of
  the paper; this is the usual definition, and the proof uses it);
* event concerning n observations: a set of the form `{ω | ω↾n ∈ T}`;
* computable law (`ComputableLaw`): there is a computable `P : List Bool → ℕ × ℕ` such that
  `ν(cyl σ) = P(σ).1 / P(σ).2` for every word σ. This is stronger than the usual definition
  (approximation by reals): the cylinder probabilities are exactly computable rationals.

The construction is the paper's: μ′(st) = q_s · 2^(−|t|), where q is a rational probability
vector on the words of length n. We define the measure μ′ as a finite mixture of product
measures: the word s has weight q_s, and the component belonging to s fixes the first n bits
to s, followed by a fair coin.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Describability.CantorSpace

/-! ## Words of length n and cylinders -/

/-- The finite set of words of length `n`. -/
def W (n : ℕ) : Finset (List Bool) := (allLists n).toFinset

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem mem_W {n : ℕ} {s : List Bool} : s ∈ W n ↔ s.length = n := by
  simp [W, mem_allLists]

#print axioms Describability.CantorSpace.mem_W

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem nodup_allLists (n : ℕ) : (allLists n).Nodup := by
  induction n with
  | zero => simp [allLists]
  | succ n ih =>
    simp only [allLists]
    rw [List.nodup_flatMap]
    refine ⟨fun s _ => by simp, ih.imp fun {a b} hne => ?_⟩
    intro x hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp_all

#print axioms Describability.CantorSpace.nodup_allLists

/-- The cylinder of sequences beginning with the word `σ`, `[σ]`. -/
def cyl (σ : List Bool) : Set Cantor := {ω | pref ω σ.length = σ}

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem getD_pref (ω : Cantor) {n i : ℕ} (hi : i < n) : (pref ω n).getD i false = ω i := by
  simp [pref, List.getD_eq_getElem?_getD, hi]

#print axioms Describability.CantorSpace.getD_pref

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem cyl_eq_pi (σ : List Bool) :
    cyl σ = Set.pi (Finset.range σ.length : Set ℕ) fun i => {σ.getD i false} := by
  ext ω
  simp only [cyl, mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, mem_singleton_iff]
  constructor
  · intro h i hi
    rw [← getD_pref ω hi, h]
  · intro h
    apply List.ext_getElem (by simp [length_pref])
    intro i h1 h2
    rw [getElem_pref, h i h2]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

#print axioms Describability.CantorSpace.cyl_eq_pi

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem measurableSet_cyl (σ : List Bool) : MeasurableSet (cyl σ) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_singleton _

#print axioms Describability.CantorSpace.measurableSet_cyl

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem ev_eq (n : ℕ) (T : Set (List Bool)) [DecidablePred (· ∈ T)] :
    {ω : Cantor | pref ω n ∈ T} = ⋃ s ∈ (W n).filter (· ∈ T), cyl s := by
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, mem_W, cyl, exists_prop]
  constructor
  · intro h
    exact ⟨pref ω n, ⟨length_pref ω n, h⟩, by rw [length_pref]⟩
  · rintro ⟨s, ⟨hs, hT⟩, hω⟩
    rw [hs] at hω
    rwa [hω]

#print axioms Describability.CantorSpace.ev_eq

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem pairwiseDisjoint_cyl (n : ℕ) (F : Finset (List Bool)) (hF : F ⊆ W n) :
    (F : Set (List Bool)).PairwiseDisjoint cyl := by
  intro s hs t ht hne
  refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
  have hs' := mem_W.1 (hF hs)
  have ht' := mem_W.1 (hF ht)
  simp only [cyl, mem_ofPred_eq] at h1 h2
  rw [hs'] at h1
  rw [ht'] at h2
  exact h1.symm.trans h2

#print axioms Describability.CantorSpace.pairwiseDisjoint_cyl

/-- The probability of an event concerning n observations is the sum of the probabilities of the
cylinders. -/
theorem measureReal_ev (μ : Measure Cantor) [IsFiniteMeasure μ] (n : ℕ) (T : Set (List Bool))
    [DecidablePred (· ∈ T)] :
    μ.real {ω : Cantor | pref ω n ∈ T} = ∑ s ∈ (W n).filter (· ∈ T), μ.real (cyl s) := by
  rw [ev_eq]
  exact measureReal_biUnion_finset (pairwiseDisjoint_cyl n _ (Finset.filter_subset _ _))
    fun s _ => measurableSet_cyl s

#print axioms Describability.CantorSpace.measureReal_ev

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem sum_cyl_eq_one (μ : Measure Cantor) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ s ∈ W n, μ.real (cyl s) = 1 := by
  classical
  have h := measureReal_ev μ n Set.univ
  simp only [mem_univ, ofPred_true, Finset.filter_true] at h
  rw [← h, probReal_univ]

#print axioms Describability.CantorSpace.sum_cyl_eq_one

/-! ## Total variation distance -/

/-- The total variation distance between the distributions of the first `n` observations. -/
noncomputable def dTV (μ ν : Measure Cantor) (n : ℕ) : ℝ :=
  (∑ s ∈ W n, |μ.real (cyl s) - ν.real (cyl s)|) / 2

/-- If the differences sum to 0, then the absolute value of any partial sum is at most half the
sum of the absolute values of the differences (the justification in Theorem 6 of the paper). -/
theorem abs_sum_filter_le {ι : Type*} (F : Finset ι) (x : ι → ℝ) (h0 : ∑ i ∈ F, x i = 0)
    (p : ι → Prop) [DecidablePred p] :
    |∑ i ∈ F.filter p, x i| ≤ (∑ i ∈ F, |x i|) / 2 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not F p x
  have habs := Finset.sum_filter_add_sum_filter_not F p fun i => |x i|
  have h1 := Finset.abs_sum_le_sum_abs (fun i => x i) (F.filter p)
  have h2 := Finset.abs_sum_le_sum_abs (fun i => x i) (F.filter fun i => ¬ p i)
  have heq : |∑ i ∈ F.filter p, x i| = |∑ i ∈ F.filter (fun i => ¬ p i), x i| := by
    rw [h0] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, abs_neg]
  linarith

#print axioms Describability.CantorSpace.abs_sum_filter_le

/-- In the paper: Theorem 6, second sentence. For any event `A` concerning the first `n`
observations, `|μ(A) − ν(A)| ≤ d_TV`. -/
theorem thm6_event (μ ν : Measure Cantor) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (T : Set (List Bool)) [DecidablePred (· ∈ T)] :
    |μ.real {ω | pref ω n ∈ T} - ν.real {ω | pref ω n ∈ T}| ≤ dTV μ ν n := by
  rw [measureReal_ev, measureReal_ev, ← Finset.sum_sub_distrib]
  apply abs_sum_filter_le
  rw [Finset.sum_sub_distrib, sum_cyl_eq_one, sum_cyl_eq_one, sub_self]

#print axioms Describability.CantorSpace.thm6_event

/-! ## Computable law and the construction of the approximating μ′ -/

/-- Computable law: the probability of every cylinder is a computably given rational number
(numerator, denominator). -/
def ComputableLaw (ν : Measure Cantor) : Prop :=
  ∃ P : List Bool → ℕ × ℕ, Computable P ∧
    ∀ w, (P w).2 ≠ 0 ∧ ν.real (cyl w) = ((P w).1 : ℝ) / (P w).2

/-- The `i`-th factor of the product measure belonging to the word `t`: the first `n` bits fixed
to `t`, followed by a fair coin. -/
noncomputable def factor (n : ℕ) (t : List Bool) (i : ℕ) : Measure Bool :=
  if i < n then Measure.dirac (t.getD i false) else bernoulliMeasure true false half

instance (n : ℕ) (t : List Bool) (i : ℕ) : IsProbabilityMeasure (factor n t i) := by
  unfold factor; split_ifs <;> infer_instance

/-- The law that fixes the first `n` bits to `t` and then tosses a fair coin. -/
noncomputable def piS (n : ℕ) (t : List Bool) : Measure Cantor :=
  Measure.infinitePi (factor n t)

instance (n : ℕ) (t : List Bool) : IsProbabilityMeasure (piS n t) := by
  unfold piS; infer_instance

/-- The approximating law: the mixture of the words `t` of length `n` with weights `a t / D`. -/
noncomputable def law (a : List Bool → ℕ) (D n : ℕ) : Measure Cantor :=
  ∑ t ∈ W n, ((a t : ℝ≥0∞) / D) • piS n t

/-- `t` and `w` agree on the first `min |w| n` bits. -/
def agreeB (n : ℕ) (t w : List Bool) : Bool :=
  (List.range (min w.length n)).all fun i => t.getD i false == w.getD i false

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem agreeB_iff (n : ℕ) (t w : List Bool) :
    agreeB n t w = true ↔ ∀ i < min w.length n, t.getD i false = w.getD i false := by
  simp [agreeB, List.all_eq_true, List.mem_range]

#print axioms Describability.CantorSpace.agreeB_iff

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem factor_singleton (n : ℕ) (t : List Bool) (i : ℕ) (b : Bool) :
    factor n t i {b} =
      if i < n then (if t.getD i false = b then 1 else 0) else 2⁻¹ := by
  unfold factor
  split_ifs with h1 h2
  · rw [Measure.dirac_apply, Set.indicator_of_mem (by simpa using h2)]; rfl
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using h2)]
  · exact ber_half_singleton b

#print axioms Describability.CantorSpace.factor_singleton

/-- `f` and `g` agree at the first `k` positions. -/
def Agree (f g : ℕ → Bool) (k : ℕ) : Prop := ∀ i < k, f i = g i

instance (f g : ℕ → Bool) (k : ℕ) : Decidable (Agree f g k) := by
  unfold Agree; infer_instance

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem agree_succ (f g : ℕ → Bool) (k : ℕ) :
    Agree f g (k + 1) ↔ Agree f g k ∧ f k = g k := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h1 i h
    · rw [h]; exact h2

#print axioms Describability.CantorSpace.agree_succ

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem prod_factor (f g : ℕ → Bool) (n m : ℕ) :
    ∏ i ∈ Finset.range m, (if i < n then (if f i = g i then (1 : ℝ≥0∞) else 0) else 2⁻¹) =
      (if Agree f g (min m n) then 1 else 0) * 2⁻¹ ^ (m - n) := by
  induction m with
  | zero => simp [Agree]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases hm : m < n
    · have e1 : min (m + 1) n = m + 1 := by omega
      have e2 : min m n = m := by omega
      have e3 : m + 1 - n = 0 := by omega
      have e4 : m - n = 0 := by omega
      rw [e1, e2, e3, e4]
      by_cases hall : Agree f g m
      · by_cases hfm : f m = g m
        · simp only [hm, hall, hfm, (agree_succ f g m).2 ⟨hall, hfm⟩, ↓reduceIte]
          simp
        · have : ¬ Agree f g (m + 1) := fun h => hfm ((agree_succ f g m).1 h).2
          simp only [hm, hall, hfm, this, ↓reduceIte]
          simp
      · have : ¬ Agree f g (m + 1) := fun h => hall ((agree_succ f g m).1 h).1
        simp only [hm, hall, this, ↓reduceIte]
        simp
    · have e1 : min (m + 1) n = min m n := by omega
      have e3 : m + 1 - n = m - n + 1 := by omega
      rw [e1, e3, pow_succ, mul_assoc]
      simp only [hm, ↓reduceIte]

#print axioms Describability.CantorSpace.prod_factor

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem piS_cyl (n : ℕ) (t w : List Bool) :
    piS n t (cyl w) =
      (if agreeB n t w = true then 1 else 0) * 2⁻¹ ^ (w.length - n) := by
  rw [cyl_eq_pi, piS, Measure.infinitePi_pi]
  swap
  · intro i _; exact measurableSet_singleton _
  simp only [factor_singleton]
  rw [prod_factor (fun i => t.getD i false) (fun i => w.getD i false)]
  congr 2
  exact propext (agreeB_iff n t w).symm

#print axioms Describability.CantorSpace.piS_cyl

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem law_apply (a : List Bool → ℕ) (D n : ℕ) (A : Set Cantor) :
    law a D n A = ∑ t ∈ W n, ((a t : ℝ≥0∞) / D) * piS n t A := by
  rw [law, _root_.sum_apply]
  simp

#print axioms Describability.CantorSpace.law_apply

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem law_univ (a : List Bool → ℕ) (D n : ℕ) (hD : D ≠ 0) (hsum : ∑ t ∈ W n, a t = D) :
    law a D n Set.univ = 1 := by
  rw [law_apply]
  simp only [measure_univ, mul_one]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hD) (by simp)

#print axioms Describability.CantorSpace.law_univ

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem law_isProb (a : List Bool → ℕ) (D n : ℕ) (hD : D ≠ 0) (hsum : ∑ t ∈ W n, a t = D) :
    IsProbabilityMeasure (law a D n) :=
  ⟨law_univ a D n hD hsum⟩

#print axioms Describability.CantorSpace.law_isProb

/-- The cylinder probabilities of the approximating law (in real form):
`ν(cyl w) = (Σ_{t agrees with w} a t) / (D · 2^(|w|−n))`. -/
theorem law_real_cyl (a : List Bool → ℕ) (D n : ℕ) (hD : D ≠ 0) (w : List Bool) :
    (law a D n).real (cyl w) =
      ((∑ t ∈ W n, cond (agreeB n t w) (a t) 0 : ℕ) : ℝ) / ((D * 2 ^ (w.length - n) : ℕ) : ℝ) := by
  rw [measureReal_def, law_apply, ENNReal.toReal_sum]
  · simp only [piS_cyl, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    cases agreeB n t w
    · simp
    · simp; field_simp
  · intro t _
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by exact_mod_cast hD)) ?_
    exact measure_ne_top _ _

#print axioms Describability.CantorSpace.law_real_cyl

/-- Weight function given by a table: the weight of `t` is the entry of the list `tbl`
corresponding to `t`. -/
def tblFun (n : ℕ) (tbl : List ℕ) (t : List Bool) : ℕ := tbl.getD ((allLists n).idxOf t) 0

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem tblFun_map (n : ℕ) (a : List Bool → ℕ) {t : List Bool} (ht : t ∈ W n) :
    tblFun n ((allLists n).map a) t = a t := by
  have hmem : t ∈ allLists n := mem_allLists.2 (mem_W.1 ht)
  have hlt := List.idxOf_lt_length_of_mem hmem
  simp only [tblFun, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hlt]
  simp [List.getElem_idxOf]

#print axioms Describability.CantorSpace.tblFun_map

/-- The list form of the numerator (for computability). -/
def numL (n : ℕ) (tbl : List ℕ) (w : List Bool) : ℕ :=
  ((allLists n).map fun t => cond (agreeB n t w) (tblFun n tbl t) 0).sum

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem numL_eq (n : ℕ) (tbl : List ℕ) (w : List Bool) :
    numL n tbl w = ∑ t ∈ W n, cond (agreeB n t w) (tblFun n tbl t) 0 := by
  rw [numL, W, List.sum_toFinset _ (nodup_allLists n)]

#print axioms Describability.CantorSpace.numL_eq

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem primrec_agreeB (n : ℕ) : Primrec₂ fun (w t : List Bool) => agreeB n t w := by
  have hrange : Primrec fun z : List Bool × List Bool => List.range (min z.1.length n) :=
    Primrec.list_range.comp (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.const n))
  have hbeq : Primrec₂ (fun a b : Bool => a == b) := Primrec.dom_bool₂ _
  have hp : Primrec₂ fun (z : List Bool × List Bool) (i : ℕ) =>
      z.2.getD i false == z.1.getD i false :=
    hbeq.comp ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_all hrange hp

#print axioms Describability.CantorSpace.primrec_agreeB

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem primrec_tblFun (n : ℕ) (tbl : List ℕ) : Primrec (tblFun n tbl) := by
  refine ((Primrec.list_getD 0).comp (Primrec.const tbl)
    (Primrec.list_idxOf.comp Primrec.id (Primrec.const (allLists n)))).of_eq fun t => ?_
  have hinst : (instBEqOfDecidableEq : BEq (List Bool)) = List.instBEq :=
    lawful_beq_subsingleton _ _
  simp only [tblFun, id]
  exact congrArg (fun inst : BEq (List Bool) => tbl.getD (@List.idxOf _ inst t (allLists n)) 0) hinst

#print axioms Describability.CantorSpace.primrec_tblFun

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem primrec_numL (n : ℕ) (tbl : List ℕ) : Primrec (numL n tbl) := by
  have hg : Primrec₂ fun (w t : List Bool) => cond (agreeB n t w) (tblFun n tbl t) 0 :=
    Primrec.cond (primrec_agreeB n) ((primrec_tblFun n tbl).comp Primrec.snd) (Primrec.const 0)
  exact Primrec.list_sum (Primrec.list_map (Primrec.const (allLists n)) hg)

#print axioms Describability.CantorSpace.primrec_numL

/-- The approximating law given by a table is computable. -/
theorem law_computable (n : ℕ) (tbl : List ℕ) (D : ℕ) (hD : D ≠ 0) :
    ComputableLaw (law (tblFun n tbl) D n) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine ⟨fun w => (numL n tbl w, D * 2 ^ (w.length - n)), ?_, fun w => ⟨?_, ?_⟩⟩
  · exact (Primrec.pair (primrec_numL n tbl)
      (Primrec.nat_mul.comp (Primrec.const D) (hpow.comp (Primrec.const 2)
        (Primrec.nat_sub.comp Primrec.list_length (Primrec.const n))))).to_comp
  · simp [hD]
  · rw [law_real_cyl _ _ _ hD]
    dsimp only
    rw [numL_eq]

#print axioms Describability.CantorSpace.law_computable

/-! ## Rational approximation and Theorem 6 -/

/-- Approximation of a probability vector by rationals with a common denominator, to within `2ε`
in L¹ (the proof of Theorem 6 of the paper: "by the density of the rational numbers …"). -/
theorem approx {ι : Type*} [DecidableEq ι] (F : Finset ι) {s₀ : ι} (hs₀ : s₀ ∈ F) (p : ι → ℝ)
    (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s ∈ F, p s = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : ι → ℕ, ∑ s ∈ F, a s = D ∧
      ∑ s ∈ F, |p s - (a s : ℝ) / D| ≤ 2 * ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((F.card : ℝ) / ε)
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨s₀, hs₀⟩
  have hKpos : (0 : ℝ) < K := lt_trans (div_pos hcard hε) hK
  have hK0 : 0 < K := by exact_mod_cast hKpos
  set F' := F.erase s₀ with hF'
  let fl : ι → ℕ := fun s => ⌊p s * K⌋₊
  set S' := ∑ s ∈ F', fl s with hS'
  have hfl_le : ∀ s, (fl s : ℝ) ≤ p s * K := fun s => Nat.floor_le (mul_nonneg (hp0 s) hKpos.le)
  have hfl_gt : ∀ s, p s * K < fl s + 1 := fun s => Nat.lt_floor_add_one (p s * K)
  have hp1' : p s₀ + ∑ s ∈ F', p s = 1 := by rw [hF', Finset.add_sum_erase F p hs₀, hp1]
  have hS'le : (S' : ℝ) ≤ K := by
    calc (S' : ℝ) = ∑ s ∈ F', (fl s : ℝ) := by rw [hS', Nat.cast_sum]
      _ ≤ ∑ s ∈ F', p s * K := Finset.sum_le_sum fun s _ => hfl_le s
      _ = (∑ s ∈ F', p s) * K := by rw [Finset.sum_mul]
      _ ≤ 1 * K := by
          apply mul_le_mul_of_nonneg_right _ hKpos.le
          linarith [hp0 s₀]
      _ = K := one_mul _
  have hS'leN : S' ≤ K := by exact_mod_cast hS'le
  let a : ι → ℕ := fun s => if s = s₀ then K - S' else fl s
  have haF' : ∀ s ∈ F', a s = fl s := fun s hs => by simp [a, Finset.ne_of_mem_erase hs]
  refine ⟨K, hK0, a, ?_, ?_⟩
  · rw [← Finset.add_sum_erase F a hs₀, Finset.sum_congr rfl haF', ← hS']
    simp only [a, ite_true]
    omega
  · -- the error of a single term on F' is at most 1/K
    have hterm : ∀ s ∈ F', |p s - (a s : ℝ) / K| ≤ 1 / K := by
      intro s hs
      rw [haF' s hs]
      have e : p s - (fl s : ℝ) / K = (p s * K - fl s) / K := by field_simp
      rw [e, abs_div, abs_of_pos hKpos, abs_of_nonneg (by linarith [hfl_le s])]
      exact div_le_div_of_nonneg_right (by linarith [hfl_gt s]) hKpos.le
    -- the error of the s₀ term is at most the sum of the other errors
    have hs₀term : |p s₀ - (a s₀ : ℝ) / K| ≤ ∑ s ∈ F', |p s - (a s : ℝ) / K| := by
      have ha0 : (a s₀ : ℝ) = K - S' := by
        simp only [a, ite_true]; rw [Nat.cast_sub hS'leN]
      have hsumF' : ∑ s ∈ F', (a s : ℝ) / K = (S' : ℝ) / K := by
        rw [← Finset.sum_div, hS', Nat.cast_sum]
        congr 1
        exact Finset.sum_congr rfl fun s hs => by rw [haF' s hs]
      have hpF' : ∑ s ∈ F', p s = 1 - p s₀ := by linarith
      have e : p s₀ - (a s₀ : ℝ) / K = -∑ s ∈ F', (p s - (a s : ℝ) / K) := by
        rw [Finset.sum_sub_distrib, hsumF', ha0, hpF']
        field_simp
        ring
      rw [e, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hF'sum : ∑ s ∈ F', |p s - (a s : ℝ) / K| ≤ F.card / K := by
      calc ∑ s ∈ F', |p s - (a s : ℝ) / K| ≤ ∑ s ∈ F', (1 / K : ℝ) := Finset.sum_le_sum hterm
        _ = F'.card / K := by simp [div_eq_mul_inv]
        _ ≤ F.card / K := by
            apply div_le_div_of_nonneg_right _ hKpos.le
            exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    have hlt : (F.card : ℝ) / K < ε := by
      rw [div_lt_iff₀ hKpos]
      rw [div_lt_iff₀ hε] at hK
      linarith
    rw [← Finset.add_sum_erase F _ hs₀]
    linarith

#print axioms Describability.CantorSpace.approx

-- Auxiliary lemma for Theorem 6; no separate counterpart in the paper (formalization tool).
theorem agreeB_same {n : ℕ} {t w : List Bool} (ht : t.length = n) (hw : w.length = n) :
    agreeB n t w = true ↔ t = w := by
  rw [agreeB_iff, hw, min_self]
  constructor
  · intro h
    apply List.ext_getElem (by rw [ht, hw])
    intro i h1 h2
    have := h i (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this
  · rintro rfl i _
    rfl

#print axioms Describability.CantorSpace.agreeB_same

/-- In the paper: Theorem 6. For any law μ, any `n` and any `ε > 0` there is a computable law μ′
such that the total variation distance between the distributions of the first `n` observations
is at most `ε`. (Hence, by `thm6_event`, `|μ(A) − μ′(A)| ≤ ε` for every event concerning `n`
observations.)

Deviation: the paper assumes n ≥ 1; this is not needed here. -/
theorem thm6 (μ : Measure Cantor) [IsProbabilityMeasure μ] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Measure Cantor, IsProbabilityMeasure ν ∧ ComputableLaw ν ∧ dTV μ ν n ≤ ε := by
  classical
  have hs₀ : List.replicate n false ∈ W n := mem_W.2 (by simp)
  obtain ⟨D, hD, a, hsum, herr⟩ := approx (W n) hs₀ (fun s => μ.real (cyl s))
    (fun _ => measureReal_nonneg) (sum_cyl_eq_one μ n) hε
  set tbl := (allLists n).map a with htbl
  have hsum' : ∑ t ∈ W n, tblFun n tbl t = D := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun t ht => tblFun_map n a ht
  refine ⟨law (tblFun n tbl) D n, law_isProb _ _ _ hD.ne' hsum', law_computable n tbl D hD.ne',
    ?_⟩
  -- on words of length n, ν(cyl s) = a s / D
  have hcyl : ∀ s ∈ W n, (law (tblFun n tbl) D n).real (cyl s) = (a s : ℝ) / D := by
    intro s hs
    have hsn := mem_W.1 hs
    rw [law_real_cyl _ _ _ hD.ne', hsn, Nat.sub_self, pow_zero, mul_one]
    congr 2
    have hterm : ∀ t ∈ W n, cond (agreeB n t s) (tblFun n tbl t) 0 =
        if t = s then a s else 0 := by
      intro t ht
      have hagree := agreeB_same (mem_W.1 ht) hsn
      by_cases h : t = s
      · subst h
        simp only [hagree.2 rfl, Bool.cond_true, ite_true]
        rw [htbl]
        exact tblFun_map n a ht
      · have : agreeB n t s = false := by
          cases hb : agreeB n t s
          · rfl
          · exact absurd (hagree.1 hb) h
        simp [h, this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hs]
  unfold dTV
  rw [Finset.sum_congr rfl fun s hs => by rw [hcyl s hs]]
  linarith

#print axioms Describability.CantorSpace.thm6

/-- In the paper: Section 3.4: "its law (the distribution of the fair coin), however, is
computable": every word `w` has probability `1 / 2^|w|`. -/
theorem coin_half_computableLaw : ComputableLaw (coin half) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine ⟨fun w => (1, 2 ^ w.length), ?_, fun w => ⟨by simp, ?_⟩⟩
  · exact (Primrec.pair (Primrec.const 1)
      (hpow.comp (Primrec.const 2) Primrec.list_length)).to_comp
  · have h : coin half (cyl w) = 2⁻¹ ^ w.length := by
      rw [cyl_eq_pi, coin, Measure.infinitePi_pi]
      · simp [ber_half_singleton]
      · intro i _; exact measurableSet_singleton _
    rw [measureReal_def, h]
    simp

#print axioms Describability.CantorSpace.coin_half_computableLaw

end Describability.CantorSpace
