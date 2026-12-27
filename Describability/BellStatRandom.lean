import Describability.BellStat

/-!
# Statistical Bell-type certification with random inputs

In the paper: Section 4.7 and Section 5.8 (second open question), continued from `BellStat.lean`.

* **Probability 1.** If the questions are drawn independently from ν, the inputs are ν-stochastic
  with probability 1 (`stochastic_ae`; also if the distribution of round i only tends to ν,
  `stochastic_ae_of_tendsto`). Hence with probability 1 no computable local model exceeds the
  classical value (`certifies_stat_ae`).
* **One model fixed in advance**, computable or not: the probability that its rate exceeds the
  classical value by ε after n rounds is at most exp(-ε² n / 4) (`fixed_model_tail`), so the upper
  limit of its rate is at most the classical value with probability 1 (`fixed_model_stat_ae`). This
  is the usual statistical Bell argument (bounds of this type: Gill 2003; Bierhorst 2014, with the
  sharper binomial tail); it excludes locality, not computability.
* **Exactness needs uniform questions.** For the games of `localMachine_iff` the equivalence "a
  computable model exceeds the classical value on z iff z is not ν-stochastic" holds for all z only
  if ν is uniform (`stat_iff_only_uniform`). Reason: exchange two different weights; the classical
  value stays the same, but no z is stochastic for both distributions.
* **The price.** The assumption cannot be verified in the limit by any method, computable or not
  (`stochastic_not_limitVerifiable`).
-/

namespace Describability.Bell

open Set MeasureTheory ProbabilityTheory Filter Topology
open Describability.Interactive (LimitVerifiableN)
open scoped ENNReal

section Prefix

variable {Q : Type} [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]

/-- H depends only on the first n questions. -/
def OnPrefix {β : Type} (n : ℕ) (H : (ℕ → Q) → β) : Prop :=
  ∀ z z' : ℕ → Q, (∀ i < n, z i = z' i) → H z = H z'

omit [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem prefN_congr {z z' : ℕ → Q} {n : ℕ} (h : ∀ i < n, z i = z' i) {m : ℕ} (hm : m ≤ n) :
    prefN z m = prefN z' m := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < m := by simpa using h1
  simp [prefN, h i (this.trans_le hm)]

#print axioms Describability.Bell.prefN_congr

omit [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem OnPrefix.factor {β : Type} {n : ℕ} {H : (ℕ → Q) → β} (hH : OnPrefix n H) (a : Q) :
    ∃ h : (Finset.range n → Q) → β, ∀ z, H z = h fun i => z i :=
  ⟨fun w => H fun i => if hi : i ∈ Finset.range n then w ⟨i, hi⟩ else a, fun z =>
    hH _ _ fun i hi => by simp [hi]⟩

#print axioms Describability.Bell.OnPrefix.factor

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem OnPrefix.measurable {β : Type} [MeasurableSpace β] {n : ℕ} {H : (ℕ → Q) → β}
    (hH : OnPrefix n H) : Measurable H := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨a⟩⟩
  · have : IsEmpty (ℕ → Q) := ⟨fun z => hQ.false (z 0)⟩
    exact measurable_of_empty H
  · obtain ⟨h, e⟩ := hH.factor a
    rw [show H = h ∘ fun (z : ℕ → Q) (i : Finset.range n) => z i from funext e]
    exact (measurable_of_finite h).comp (by fun_prop)

#print axioms Describability.Bell.OnPrefix.measurable

variable (νs : ℕ → Measure Q) [∀ i, IsProbabilityMeasure (νs i)]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- The next question is independent of the past ones. -/
theorem lintegral_next (n : ℕ) {H : (ℕ → Q) → ℝ≥0∞} (hH : OnPrefix n H) (a : Q) :
    ∫⁻ z, H z * ({z : ℕ → Q | z n = a}.indicator 1 z) ∂(Measure.infinitePi νs) =
      (∫⁻ z, H z ∂(Measure.infinitePi νs)) * νs n {a} := by
  classical
  obtain ⟨h, e⟩ := hH.factor a
  have hi : iIndepFun (fun (i : ℕ) (z : ℕ → Q) => z i) (Measure.infinitePi νs) :=
    iIndepFun_infinitePi (P := νs) (X := fun _ q => q) fun _ => measurable_id
  have hST := hi.indepFun_finset (Finset.range n) {n} (by simp) fun i => measurable_pi_apply i
  let ψ : (({n} : Finset ℕ) → Q) → ℝ≥0∞ := fun w =>
    if w ⟨n, Finset.mem_singleton_self n⟩ = a then 1 else 0
  have hc := hST.comp (measurable_of_finite h) (measurable_of_finite ψ)
  have hms : MeasurableSet {z : ℕ → Q | z n = a} :=
    (measurable_pi_apply (X := fun _ : ℕ => Q) n) (measurableSet_singleton a)
  have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (((measurable_of_finite h).comp (by fun_prop)).aemeasurable)
    (((measurable_of_finite ψ).comp (by fun_prop)).aemeasurable) hc
  have e2 : ∀ z : ℕ → Q, {z : ℕ → Q | z n = a}.indicator (1 : (ℕ → Q) → ℝ≥0∞) z =
      (ψ ∘ fun (z : ℕ → Q) (i : ({n} : Finset ℕ)) => z i) z := fun z => by
    simp [ψ, Set.indicator_apply]
  have e3 : ∫⁻ z, {z : ℕ → Q | z n = a}.indicator (1 : (ℕ → Q) → ℝ≥0∞) z
      ∂(Measure.infinitePi νs) = νs n {a} := by
    rw [lintegral_indicator_one hms]
    have := Measure.infinitePi_map_eval νs n
    rw [← this, Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton a)]
    rfl
  rw [← e3]
  simp only [e, e2]
  exact h1

#print axioms Describability.Bell.lintegral_next

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- Two laws that agree in the first n rounds give the same probability to an event about the first
n rounds. -/
theorem law_agree (νs' : ℕ → Measure Q) [∀ i, IsProbabilityMeasure (νs' i)] {n : ℕ}
    (h : ∀ i < n, νs i = νs' i) {P : (ℕ → Q) → Prop} (hP : OnPrefix n P) :
    Measure.infinitePi νs {z | P z} = Measure.infinitePi νs' {z | P z} := by
  have : Nonempty Q := (νs 0).nonempty_of_neZero
  obtain ⟨p, e⟩ := hP.factor (Classical.arbitrary Q)
  have key : ∀ (μs : ℕ → Measure Q) [∀ i, IsProbabilityMeasure (μs i)],
      Measure.infinitePi μs {z | P z} =
        Measure.pi (fun i : Finset.range n => μs i) {w | p w} := by
    intro μs _
    rw [← Measure.infinitePi_map_restrict (μ := μs) (I := Finset.range n),
      Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet]
    congr 1
    ext z
    simp only [mem_ofPred_eq, e z, mem_preimage]
    rfl
  rw [key νs, key νs']
  have : (fun i : Finset.range n => νs i) = fun i : Finset.range n => νs' i :=
    funext fun i => h i (Finset.mem_range.1 i.2)
  simp only [this]

#print axioms Describability.Bell.law_agree

end Prefix

/-! ## The exponential bound -/

section Exponential

variable {Q : Type} [Fintype Q]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem weight_mem {w : Q → ℝ} (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) (P : Q → Bool) :
    0 ≤ weight w P ∧ weight w P ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun q _ => by split_ifs; exacts [h0 q, le_rfl]
  · rw [← h1]
    exact Finset.sum_le_sum fun q _ => by split_ifs; exacts [le_rfl, h0 q]

#print axioms Describability.Bell.weight_mem

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- One round: the exponential moment of the error is at most 1 + r². -/
theorem one_round {w : Q → ℝ} (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) (P : Q → Bool) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ q, w q * Real.exp (-r * ((if P q = true then 1 else 0) - weight w P)) ≤ 1 + r ^ 2 := by
  obtain ⟨hw0, hw1⟩ := weight_mem h0 h1 P
  let x : Q → ℝ := fun q => -r * ((if P q = true then 1 else 0) - weight w P)
  have hx : ∀ q, |x q| ≤ r := fun q => by
    simp only [x, abs_mul, abs_neg, abs_of_nonneg hr0]
    refine mul_le_of_le_one_right hr0 (_root_.abs_le.2 ?_)
    split_ifs <;> constructor <;> linarith
  have hexp : ∀ q, Real.exp (x q) ≤ 1 + x q + r ^ 2 := fun q => by
    have h2 := (_root_.abs_le.1 (Real.abs_exp_sub_one_sub_id_le ((hx q).trans hr1))).2
    have h3 : x q ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [(_root_.abs_le.1 (hx q)).1])
      (_root_.abs_le.1 (hx q)).2
    linarith
  have hzero : ∑ q, w q * x q = 0 := by
    have e : ∀ q, w q * x q = -r * ((if P q = true then w q else 0) - w q * weight w P) :=
      fun q => by simp only [x]; split_ifs <;> ring
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    simp [weight]
  calc ∑ q, w q * Real.exp (x q) ≤ ∑ q, w q * (1 + x q + r ^ 2) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hexp q) (h0 q)
    _ = ∑ q, w q + ∑ q, w q * x q + (∑ q, w q) * r ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = 1 + r ^ 2 := by rw [h1, hzero]; ring

#print axioms Describability.Bell.one_round

variable [MeasurableSpace Q]

/-- The weights of a measure on the questions. -/
noncomputable def wt (μ : Measure Q) (q : Q) : ℝ := μ.real {q}

omit [Fintype Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem wt_nonneg (μ : Measure Q) (q : Q) : 0 ≤ wt μ q := measureReal_nonneg

#print axioms Describability.Bell.wt_nonneg

variable [MeasurableSingletonClass Q]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem sum_wt (μ : Measure Q) [IsProbabilityMeasure μ] : ∑ q, wt μ q = 1 := by
  simp [wt]

#print axioms Describability.Bell.sum_wt

/-- The error (hits minus expected hits) if the question of round i has the law νs i. -/
noncomputable def err (νs : ℕ → Measure Q) (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((if g (prefN z i) (z i) = true then 1 else 0) -
    weight (wt (νs i)) (g (prefN z i)))

omit [MeasurableSingletonClass Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem err_onPrefix (νs : ℕ → Measure Q) (g : List Q → Q → Bool) (n : ℕ) :
    OnPrefix n fun z => err νs g z n := by
  intro z z' h
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [prefN_congr h hi'.le, h i hi']

#print axioms Describability.Bell.err_onPrefix

variable (νs : ℕ → Measure Q) [∀ i, IsProbabilityMeasure (νs i)]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- The exponential moment of the error after n rounds is at most (1 + r²)ⁿ. The rule g is
arbitrary. -/
theorem exp_moment (g : List Q → Q → Bool) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-r * err νs g z n)) ∂(Measure.infinitePi νs) ≤
      ENNReal.ofReal ((1 + r ^ 2) ^ n) := by
  classical
  induction n with
  | zero => simp [err]
  | succ n ih =>
    let x : (ℕ → Q) → Q → ℝ := fun z a =>
      (if g (prefN z n) a = true then 1 else 0) - weight (wt (νs n)) (g (prefN z n))
    let G : Q → (ℕ → Q) → ℝ≥0∞ := fun a z =>
      ENNReal.ofReal (Real.exp (-r * (err νs g z n + x z a)))
    have hG : ∀ a, OnPrefix n (G a) := fun a z z' h => by
      simp only [G, x]
      rw [show err νs g z n = err νs g z' n from err_onPrefix νs g n z z' h, prefN_congr h le_rfl]
    have e1 : ∀ z, ENNReal.ofReal (Real.exp (-r * err νs g z (n + 1))) =
        ∑ a, G a z * ({z : ℕ → Q | z n = a}.indicator 1 z) := fun z => by
      rw [Finset.sum_eq_single (z n)]
      · simp only [G, x, Set.indicator_apply, mem_ofPred_eq, ↓reduceIte, Pi.one_apply, mul_one]
        rw [err, Finset.sum_range_succ]; rfl
      · intro b _ hb; simp [hb.symm]
      · simp
    have hind : ∀ a, Measurable ({z : ℕ → Q | z n = a}.indicator (1 : (ℕ → Q) → ℝ≥0∞)) := fun a =>
      measurable_one.indicator
        ((measurable_pi_apply (X := fun _ : ℕ => Q) n) (measurableSet_singleton a))
    have hpt : ∀ z, ∑ a, G a z * νs n {a} ≤
        ENNReal.ofReal (1 + r ^ 2) * ENNReal.ofReal (Real.exp (-r * err νs g z n)) := fun z => by
      have h2 : ∀ a, G a z * νs n {a} = ENNReal.ofReal
          (Real.exp (-r * err νs g z n) * (wt (νs n) a * Real.exp (-r * x z a))) := fun a => by
        rw [show νs n {a} = ENNReal.ofReal (wt (νs n) a) by simp [wt],
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, Real.exp_add]
        congr 1; ring
      simp only [h2]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (wt_nonneg _ _) (Real.exp_pos _).le), ← Finset.mul_sum,
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (one_round (wt_nonneg _) (sum_wt _) _ hr0 hr1) (Real.exp_pos _).le)
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (-r * err νs g z (n + 1))) ∂(Measure.infinitePi νs)
        = ∑ a, ∫⁻ z, G a z * ({z : ℕ → Q | z n = a}.indicator 1 z) ∂(Measure.infinitePi νs) := by
          simp only [e1]
          exact lintegral_finsetSum _ fun a _ => (hG a).measurable.mul (hind a)
      _ = ∑ a, ∫⁻ z, G a z * νs n {a} ∂(Measure.infinitePi νs) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [lintegral_next νs n (hG a) a, lintegral_mul_const _ (hG a).measurable]
      _ = ∫⁻ z, ∑ a, G a z * νs n {a} ∂(Measure.infinitePi νs) :=
          (lintegral_finsetSum _ fun a _ => (hG a).measurable.mul_const _).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (1 + r ^ 2) * ENNReal.ofReal (Real.exp (-r * err νs g z n))
            ∂(Measure.infinitePi νs) := lintegral_mono hpt
      _ = ENNReal.ofReal (1 + r ^ 2) *
            ∫⁻ z, ENNReal.ofReal (Real.exp (-r * err νs g z n)) ∂(Measure.infinitePi νs) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 + r ^ 2) * ENNReal.ofReal ((1 + r ^ 2) ^ n) := by gcongr
      _ = ENNReal.ofReal ((1 + r ^ 2) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

#print axioms Describability.Bell.exp_moment

/-- The probability that an arbitrary rule falls short of its expected number of hits by εn after n
rounds is at most exp(-ε² n / 4). -/
theorem err_tail (g : List Q → Q → Bool) {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2) (n : ℕ) :
    Measure.infinitePi νs {z | err νs g z n ≤ -(ε * n)} ≤
      ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * n)) := by
  have hm : Measurable fun z => ENNReal.ofReal (Real.exp (-(ε / 2) * err νs g z n)) :=
    OnPrefix.measurable (n := n) fun z z' h => by
      have e : err νs g z n = err νs g z' n := err_onPrefix νs g n z z' h
      change ENNReal.ofReal (Real.exp (-(ε / 2) * err νs g z n)) = _
      rw [e]
  have hpos := Real.exp_pos (ε / 2 * (ε * n))
  calc Measure.infinitePi νs {z | err νs g z n ≤ -(ε * n)}
      ≤ Measure.infinitePi νs {z | ENNReal.ofReal (Real.exp (ε / 2 * (ε * n))) ≤
          ENNReal.ofReal (Real.exp (-(ε / 2) * err νs g z n))} := by
        refine measure_mono fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hz' : err νs g z n ≤ -(ε * n) := hz
        nlinarith [mul_le_mul_of_nonneg_left hz' (half_pos_nonneg hε)]
    _ ≤ (∫⁻ z, ENNReal.ofReal (Real.exp (-(ε / 2) * err νs g z n)) ∂(Measure.infinitePi νs)) /
          ENNReal.ofReal (Real.exp (ε / 2 * (ε * n))) :=
        meas_ge_le_lintegral_div hm.aemeasurable (by simpa using hpos) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((1 + (ε / 2) ^ 2) ^ n) / ENNReal.ofReal (Real.exp (ε / 2 * (ε * n))) := by
        gcongr
        exact exp_moment νs g (by linarith) (by linarith) n
    _ ≤ ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * n)) := by
        rw [← ENNReal.ofReal_div_of_pos hpos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hpos, ← Real.exp_add]
        calc (1 + (ε / 2) ^ 2) ^ n ≤ Real.exp ((ε / 2) ^ 2) ^ n := by
              gcongr
              linarith [Real.add_one_le_exp ((ε / 2) ^ 2)]
          _ = Real.exp (-(ε ^ 2 / 4) * n + ε / 2 * (ε * n)) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
where
  half_pos_nonneg {ε : ℝ} (h : 0 ≤ ε) : 0 ≤ ε / 2 := by linarith

#print axioms Describability.Bell.err_tail

/-- For an arbitrary rule, fixed in advance, the shortfall is o(n) with probability 1. -/
theorem err_ae (g : List Q → Q → Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂(Measure.infinitePi νs), ∀ᶠ n : ℕ in atTop, -(ε * n) ≤ err νs g z n := by
  have hδ : 0 < min ε 2 := lt_min hε two_pos
  have hs : Summable fun n : ℕ => Real.exp (-(min ε 2 ^ 2 / 4) * n) := by
    have h1 : Real.exp (-(min ε 2 ^ 2 / 4)) < 1 := 
      Real.exp_lt_one_iff.2 (by nlinarith [sq_pos_of_pos hδ])
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le h1).congr fun n => ?_
    rw [← Real.exp_natCast_mul, mul_comm]
  have h := ae_eventually_notMem (μ := Measure.infinitePi νs)
    (s := fun n => {z | err νs g z n ≤ -(min ε 2 * n)})
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (tsum_le_tsum fun n => err_tail νs g hδ.le (min_le_right _ _) n))
  filter_upwards [h] with z hz
  filter_upwards [hz] with n hn
  have hn' : -(min ε 2 * n) < err νs g z n := not_le.1 hn
  have : min ε 2 * (n : ℝ) ≤ ε * n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
  linarith

#print axioms Describability.Bell.err_ae

end Exponential

/-! ## Stochastic with probability 1 -/

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem countable_setRules (Q : Type) [Primcodable Q] :
    Countable {g : List Q → Q → Bool // Computable₂ g} := by
  let F : {g : List Q → Q → Bool // Computable₂ g} → {f : ℕ → ℕ // Computable f} := fun g =>
    ⟨fun n => (Encodable.decode (α := List Q × Q) n).elim 0 fun p => Encodable.encode (g.1 p.1 p.2),
      by
        have h1 : Computable₂ fun (_ : ℕ) (p : List Q × Q) => Encodable.encode (g.1 p.1 p.2) :=
          Computable.encode.comp (g.2.comp (Computable.fst.comp Computable.snd)
            (Computable.snd.comp Computable.snd))
        have h2 : Computable fun n : ℕ => (Encodable.decode n : Option (List Q × Q)) :=
          Computable.decode
        refine (Computable.option_casesOn h2 (Computable.const 0) h1).of_eq fun n => ?_
        cases Encodable.decode (α := List Q × Q) n <;> rfl⟩
  have hF : Function.Injective F := by
    intro g g' h
    apply Subtype.ext
    funext l q
    have := congrFun (congrArg Subtype.val h) (Encodable.encode (l, q))
    simpa [F] using this
  exact hF.countable

#print axioms Describability.Bell.countable_setRules

section AlmostSure

variable {Q : Type} [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]

omit [MeasurableSpace Q] [MeasurableSingletonClass Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem weight_sub_le (w w' : Q → ℝ) (P : Q → Bool) :
    weight w P - weight w' P ≤ ∑ q, |w q - w' q| := by
  rw [weight, weight, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs
  · exact le_abs_self _
  · simp

#print axioms Describability.Bell.weight_sub_le

variable [Primcodable Q]

/-- In the paper: Section 4.7, statistical certification with random inputs, general form: the
questions are independent, the law of round i may vary, but its weights tend to w. Then the inputs
are w-stochastic with probability 1. -/
theorem stochastic_ae_of_tendsto (νs : ℕ → Measure Q) [∀ i, IsProbabilityMeasure (νs i)]
    {w : Q → ℝ} (hw : ∀ q, Tendsto (fun i => wt (νs i) q) atTop (𝓝 (w q))) :
    ∀ᵐ z ∂(Measure.infinitePi νs), Stochastic w z := by
  have := countable_setRules Q
  have h := ae_all_iff.2 fun g : {g : List Q → Q → Bool // Computable₂ g} =>
    ae_all_iff.2 fun k : ℕ => err_ae νs g.1 (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  -- the average distance of the laws from the limit tends to 0
  have hd : Tendsto (fun i => ∑ q, |w q - wt (νs i) q|) atTop (𝓝 0) := by
    have : Tendsto (fun i => ∑ q, |w q - wt (νs i) q|) atTop (𝓝 (∑ q, |w q - w q|)) :=
      tendsto_finsetSum _ fun q _ => ((hw q).const_sub (w q)).abs
    simpa using this
  have hc := hd.cesaro
  filter_upwards [h] with z hz g hg ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [hz ⟨g, hg⟩ k, hc.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop 0] with n h1 h2 hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : expected w g z n - (hits g z n - err νs g z n) ≤
      ∑ i ∈ Finset.range n, ∑ q, |w q - wt (νs i) q| := by
    rw [hits, err, ← Finset.sum_sub_distrib, expected, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := weight_sub_le w (wt (νs i)) (g (prefN z i))
    linarith
  have h4 : ∑ i ∈ Finset.range n, ∑ q, |w q - wt (νs i) q| ≤ ε / 2 * n := by
    rw [inv_mul_eq_div, div_lt_iff₀ hpos] at h2
    exact h2.le
  have h5 : 1 / ((k : ℝ) + 1) * n ≤ ε / 2 * n := mul_le_mul_of_nonneg_right hk.le hpos.le
  linarith

#print axioms Describability.Bell.stochastic_ae_of_tendsto

/-- In the paper: Section 4.7, statistical certification with random inputs: if the questions are
drawn independently from ν, the inputs are ν-stochastic with probability 1. (No positivity of the
weights is needed.) -/
theorem stochastic_ae (ν : Measure Q) [IsProbabilityMeasure ν] :
    ∀ᵐ z ∂(drawn ν), Stochastic (wt ν) z :=
  stochastic_ae_of_tendsto (fun _ => ν) fun _ => tendsto_const_nhds

#print axioms Describability.Bell.stochastic_ae

variable {S : Type} [Finite S]

/-- In the paper: Section 4.7, statistical certification with random inputs: with probability 1 no
computable local model exceeds the classical value c(G, ν), not even infinitely often by a fixed
amount. There is one exceptional null set for all machines, so the machine may be chosen after the
inputs are known. -/
theorem certifies_stat_ae [Primcodable S] (G : Game S Q) (ν : Measure Q) [IsProbabilityMeasure ν] :
    ∀ᵐ z ∂(drawn ν), ∀ A : List Q → S,
      value G (wt ν) < limsup (winRate G A z) atTop → ¬ Computable A := by
  filter_upwards [stochastic_ae ν] with z hz A hA using certify_stat (sum_wt ν) hz hA

#print axioms Describability.Bell.certifies_stat_ae

omit [Primcodable Q] in
/-- In the paper: Section 4.7, statistical certification, finite number of rounds: a local model
fixed independently of the inputs, computable or not, exceeds the classical value by ε after n
rounds with probability at most exp(-ε² n / 4). (Bounds of this type are known: Gill 2003;
Bierhorst 2014, with the sharper binomial tail.) -/
theorem fixed_model_tail (G : Game S Q) (ν : Measure Q) [IsProbabilityMeasure ν]
    (A : List Q → S) {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2) {n : ℕ} (hn : 0 < n) :
    drawn ν {z | value G (wt ν) + ε ≤ winRate G A z n} ≤
      ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * n)) := by
  refine (measure_mono fun z hz => ?_).trans
    (err_tail (fun _ => ν) (fun l q => !G.win (A l) q) hε hε2 n)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : value G (wt ν) + ε ≤ winRate G A z n := hz
  rw [winRate, le_div_iff₀ hpos] at h1
  have h2 : expected (wt ν) (fun l q => G.win (A l) q) z n ≤ n * value G (wt ν) := by
    have := Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => weight (wt ν) (G.win (A (prefN z i)))) (value G (wt ν))
      fun i _ => weight_le_value G (wt ν) _
    simpa [expected] using this
  have h3 : err (fun _ => ν) (fun l q => !G.win (A l) q) z n =
      hits (fun l q => !G.win (A l) q) z n - expected (wt ν) (fun l q => !G.win (A l) q) z n := by
    rw [err, Finset.sum_sub_distrib]; rfl
  rw [mem_ofPred_eq, h3, hits_not, expected_not (sum_wt ν)]
  linarith

#print axioms Describability.Bell.fixed_model_tail

omit [Primcodable Q] in
/-- In the paper: Section 4.7, statistical certification, the purely probabilistic form: the rate of
won rounds of a local model fixed independently of the inputs, computable or not, has an upper limit
of at most the classical value with probability 1. This excludes locality, not computability. -/
theorem fixed_model_stat_ae (G : Game S Q) (ν : Measure Q) [IsProbabilityMeasure ν]
    (A : List Q → S) :
    ∀ᵐ z ∂(drawn ν), limsup (winRate G A z) atTop ≤ value G (wt ν) := by
  have h := ae_all_iff.2 fun k : ℕ =>
    err_ae (fun _ => ν) (fun l q => !G.win (A l) q) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [h] with z hz
  by_contra hlt
  obtain ⟨ε, hε, hf⟩ := (lt_limsup_rate (fun n => (rate_mem _ z n).1)
    (fun n => (rate_mem _ z n).2) _).1 (not_le.1 hlt)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, h1, h2, hn⟩ := (hf.and_eventually ((hz k).and (eventually_gt_atTop 0))).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hpos] at h1
  have h3 : expected (wt ν) (fun l q => G.win (A l) q) z n ≤ n * value G (wt ν) := by
    have := Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => weight (wt ν) (G.win (A (prefN z i)))) (value G (wt ν))
      fun i _ => weight_le_value G (wt ν) _
    simpa [expected] using this
  have h4 : err (fun _ => ν) (fun l q => !G.win (A l) q) z n =
      hits (fun l q => !G.win (A l) q) z n - expected (wt ν) (fun l q => !G.win (A l) q) z n := by
    rw [err, Finset.sum_sub_distrib]; rfl
  rw [h4, hits_not, expected_not (sum_wt ν)] at h2
  nlinarith

#print axioms Describability.Bell.fixed_model_stat_ae

end AlmostSure

/-! ## Exactness needs uniform questions -/

section Uniform

variable {Q : Type} [Fintype Q]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- Non-negative weights with sum 1 are the weights of a probability measure. -/
theorem exists_measure [MeasurableSpace Q] [MeasurableSingletonClass Q] {w : Q → ℝ}
    (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) :
    ∃ μ : Measure Q, IsProbabilityMeasure μ ∧ wt μ = w := by
  have hs : ∑ q, ENNReal.ofReal (w q) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => h0 q, h1, ENNReal.ofReal_one]
  let p : PMF Q := PMF.ofFintype (fun q => ENNReal.ofReal (w q)) hs
  refine ⟨p.toMeasure, PMF.toMeasure.isProbabilityMeasure p, ?_⟩
  funext q
  rw [wt, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q)]
  simp [p, h0 q]

#print axioms Describability.Bell.exists_measure

variable [Primcodable Q]

/-- Stochastic inputs exist for every distribution. -/
theorem exists_stochastic {w : Q → ℝ} (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) :
    ∃ z, Stochastic w z := by
  let : MeasurableSpace Q := ⊤
  obtain ⟨μ, hμ, rfl⟩ := exists_measure h0 h1
  exact (stochastic_ae μ).exists

#print axioms Describability.Bell.exists_stochastic

variable [DecidableEq Q] {S : Type} [Finite S] [Primcodable S]

/-- In the paper: Section 4.7, statistical certification, limits of the exactness: for a game as in
`localMachine_iff` the equivalence "a computable local model exceeds the classical value on z iff z
is not ν-stochastic" holds for every z only if ν is the uniform distribution. So the assumption
"ν-stochastic" is sufficient for every ν, and necessary exactly for the uniform one. -/
theorem stat_iff_only_uniform {G : Game S Q} (hG : G.NoPerfect) (hc : G.Critical) {w : Q → ℝ}
    (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) :
    (∀ z, (∃ A : List Q → S, Computable A ∧ value G w < limsup (winRate G A z) atTop) ↔
      ¬ Stochastic w z) ↔ w = fun _ => 1 / (Fintype.card Q : ℝ) := by
  constructor
  · intro h
    -- all weights are equal: otherwise exchange two of them
    have heq : ∀ a b, w a = w b := by
      intro a b
      by_contra hab
      let w' : Q → ℝ := w ∘ Equiv.swap a b
      have h0' : ∀ q, 0 ≤ w' q := fun q => h0 _
      have h1' : ∑ q, w' q = 1 := (Equiv.sum_comp (Equiv.swap a b) w).trans h1
      have : Nonempty Q := ⟨a⟩
      obtain ⟨q₀, hq₀⟩ := Finite.exists_min w
      have hv : value G w' = value G w := by
        rw [value_critical hG hc h0 h1 hq₀,
          value_critical hG hc h0' h1' (q₀ := Equiv.swap a b q₀) fun q => by simpa [w'] using hq₀ _]
        simp [w']
      obtain ⟨z, hz⟩ := exists_stochastic h0' h1'
      have hn : ¬ Stochastic w z := fun hz' => hab <| by
        have := congrFun (stochastic_unique h1 h1' hz' hz) a
        simpa [w'] using this
      obtain ⟨A, hA, hlt⟩ := (h z).2 hn
      exact certify_stat h1' hz (hv ▸ hlt) hA
    funext a
    have : Nonempty Q := ⟨a⟩
    have hk : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : ∑ q, w q = Fintype.card Q * w a := by
      rw [Finset.sum_congr rfl fun q _ => heq q a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1] at h2
    field_simp
    linarith
  · rintro rfl z
    exact stat_iff_uniform hG hc z

#print axioms Describability.Bell.stat_iff_only_uniform

/-- For CHSH the exactness holds for the uniform distribution of the questions and for no other. -/
theorem chsh_stat_iff_only_uniform {w : Bool × Bool → ℝ} (h0 : ∀ q, 0 ≤ w q)
    (h1 : ∑ q, w q = 1) :
    (∀ z, (∃ A, Computable A ∧ value chsh w < limsup (winRate chsh A z) atTop) ↔
      ¬ Stochastic w z) ↔ w = unif4 := by
  rw [unif4_eq]
  exact stat_iff_only_uniform chsh_noPerfect chsh_critical h0 h1

#print axioms Describability.Bell.chsh_stat_iff_only_uniform

end Uniform

/-! ## The assumption cannot be verified in the limit -/

section NotVerifiable

variable {Q : Type} [Fintype Q] [Primcodable Q]

/-- The schedule of laws: the state after k stages is (n, σ), where σ i is the index of the law of
round i, constantly k from round n on. The next stage begins at the round `next σ n`. -/
def sched (next : (ℕ → ℕ) → ℕ → ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun _ => 0)
  | k + 1 =>
    let p := sched next k
    (next p.2 p.1, fun i => if i < next p.2 p.1 then p.2 i else k + 1)

section Sched

variable {next : (ℕ → ℕ) → ℕ → ℕ} (hnext : ∀ σ n, n < next σ n)

include hnext

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem sched_mono : StrictMono fun k => (sched next k).1 :=
  strictMono_nat_of_lt_succ fun _ => hnext _ _

#print axioms Describability.Bell.sched_mono

omit hnext in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem sched_last (k i : ℕ) (hi : (sched next k).1 ≤ i) : (sched next k).2 i = k := by
  cases k with
  | zero => rfl
  | succ k => simp only [sched] at hi ⊢; simp [not_lt.2 hi]

#print axioms Describability.Bell.sched_last

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem sched_stable {k j i : ℕ} (hkj : k ≤ j) (hi : i < (sched next (k + 1)).1) :
    (sched next j).2 i = (sched next k).2 i := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    have : i < (sched next (j + 1)).1 :=
      hi.trans_le ((sched_mono hnext).monotone (by omega))
    rw [← ih]
    simp only [sched] at this ⊢
    simp [this]

#print axioms Describability.Bell.sched_stable

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem sched_diag {k i : ℕ} (hi : i < (sched next (k + 1)).1) :
    (sched next i).2 i = (sched next k).2 i := by
  have hi' : i < (sched next (i + 1)).1 := (sched_mono hnext).le_apply (x := i + 1)
  rw [← sched_stable hnext (le_max_left i k) hi', sched_stable hnext (le_max_right i k) hi]

#print axioms Describability.Bell.sched_diag

omit hnext in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem sched_tendsto : Tendsto (fun i => (sched next i).2 i) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have key : ∀ j, k ≤ j → ∀ i, (sched next k).1 ≤ i → k ≤ (sched next j).2 i := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun i hi => (sched_last k i hi).ge
    | succ j hkj ih =>
      intro i hi
      simp only [sched]
      split_ifs
      · exact ih i hi
      · omega
  filter_upwards [eventually_ge_atTop (sched next k).1, eventually_ge_atTop k] with i h1 h2
  exact key i h2 i h1

#print axioms Describability.Bell.sched_tendsto

end Sched

/-- In the paper: Section 4.7, statistical certification, the price of the assumption (the
counterpart of Theorem 2 and of `unguessable_not_limitVerifiable`): no method, computable or not,
settles permanently on "yes" exactly on the ν-stochastic input sequences (ν not concentrated on a
single question). Proof idea: a method that is right is led astray by drawing the questions from
slightly wrong distributions, which come closer to ν only after the method has said "no" with high
probability. -/
theorem stochastic_not_limitVerifiable {w : Q → ℝ} (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1)
    (hlt : ∀ q, w q < 1) : ¬ LimitVerifiableN {z : ℕ → Q | Stochastic w z} := by
  classical
  rintro ⟨M, hM⟩
  let : MeasurableSpace Q := ⊤
  have hQ : Nonempty Q := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at h1
  obtain ⟨a⟩ := hQ
  -- the perturbed weights
  let r : ℕ → Q → ℝ := fun k q =>
    (1 - 1 / ((k : ℝ) + 1)) * w q + 1 / ((k : ℝ) + 1) * if q = a then 1 else 0
  have ht : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hr0 : ∀ k q, 0 ≤ r k q := fun k q => by
    have := ht k
    have h2 : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by linarith
    simp only [r]
    split_ifs <;> nlinarith [mul_nonneg h2 (h0 q)]
  have hr1 : ∀ k, ∑ q, r k q = 1 := fun k => by
    simp only [r]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
    simp
  have hrne : ∀ k, r k ≠ w := fun k h => by
    have h2 := congrFun h a
    simp only [r, ↓reduceIte] at h2
    nlinarith [mul_pos (ht k).1 (sub_pos.2 (hlt a))]
  have hrt : ∀ q, Tendsto (fun k => r k q) atTop (𝓝 (w q)) := fun q => by
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := ((h2.const_sub 1).mul_const (w q)).add
      (h2.mul_const (if q = a then (1 : ℝ) else 0))
    simpa [r] using h3
  choose ρ hρ hρw using fun k => exists_measure (hr0 k) (hr1 k)
  -- with the tail law ρ k the method says "no" after n, with probability close to 1 before some n'
  have hstage : ∀ (σ : ℕ → ℕ) (n : ℕ), ∃ n' > n, ∀ k, (∀ i ≥ n, σ i = k) →
      Measure.infinitePi (fun i => ρ (σ i))
        {z | ∀ t, n ≤ t → t < n' → M (prefN z t) = true} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro σ n
    by_cases hσ : ∃ k, ∀ i ≥ n, σ i = k
    · obtain ⟨k, hk⟩ := hσ
      let E : ℕ → Set (ℕ → Q) := fun m => {z | ∀ t, n ≤ t → t < m → M (prefN z t) = true}
      have hEanti : Antitone E := fun m m' hm z hz t h2 h3 => hz t h2 (h3.trans_le hm)
      have hEm : ∀ m, MeasurableSet (E m) := fun m => by
        have : OnPrefix m fun z : ℕ → Q => ∀ t, n ≤ t → t < m → M (prefN z t) = true :=
          fun z z' h => by
            refine propext (forall_congr' fun t => forall_congr' fun _ => forall_congr' fun h3 => ?_)
            rw [prefN_congr h h3.le]
        have h2 := this.measurable (measurableSet_singleton True)
        convert h2 using 1
        ext z
        simp [E]
      have hE0 : Measure.infinitePi (fun i => ρ (σ i)) (⋂ m, E m) = 0 := by
        have hae := stochastic_ae_of_tendsto (fun i => ρ (σ i)) (w := r k) fun q => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop n] with i hi
          rw [hk i hi, hρw]
        refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hae)
        intro hst
        have hyes : z ∈ {z | Stochastic w z} :=
          (hM z).2 ⟨n, fun t h2 => mem_iInter.1 hz (t + 1) t h2 (Nat.lt_succ_self t)⟩
        exact hrne k (stochastic_unique (hr1 k) h1 hst hyes)
      have hlim := tendsto_measure_iInter_atTop
        (μ := Measure.infinitePi fun i => ρ (σ i)) (fun m => (hEm m).nullMeasurableSet) hEanti
        ⟨0, measure_ne_top _ _⟩
      rw [hE0] at hlim
      have hpos : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by simp) k
      obtain ⟨m, hm, hmn⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and
        (eventually_gt_atTop n)).exists
      refine ⟨m, hmn, fun k' hk' => ?_⟩
      obtain rfl : k' = k := (hk' n le_rfl).symm.trans (hk n le_rfl)
      exact hm.le
    · exact ⟨n + 1, Nat.lt_succ_self n, fun k hk => (hσ ⟨k, hk⟩).elim⟩
  choose next hnext hbound using hstage
  let N : ℕ → ℕ := fun k => (sched next k).1
  let τ : ℕ → ℕ := fun i => (sched next i).2 i
  have hN : StrictMono N := sched_mono hnext
  -- under the final law the inputs are stochastic with probability 1
  have hae : ∀ᵐ z ∂(Measure.infinitePi fun i => ρ (τ i)), Stochastic w z :=
    stochastic_ae_of_tendsto _ fun q => by
      simp only [hρw]
      exact (hrt q).comp sched_tendsto
  -- but the method says "no" in almost all stages
  have hsum : ∑' k, Measure.infinitePi (fun i => ρ (τ i))
      {z | ∀ t, N k ≤ t → t < N (k + 1) → M (prefN z t) = true} ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_ (tsum_le_tsum fun k => ?_)
    · rw [ENNReal.tsum_geometric]; simp
    · have hP : OnPrefix (N (k + 1)) fun z : ℕ → Q =>
          ∀ t, N k ≤ t → t < N (k + 1) → M (prefN z t) = true := fun z z' h => by
        refine propext (forall_congr' fun t => forall_congr' fun _ => forall_congr' fun h3 => ?_)
        rw [prefN_congr h h3.le]
      rw [law_agree (fun i => ρ (τ i)) (fun i => ρ ((sched next k).2 i))
        (fun i hi => by rw [show τ i = (sched next k).2 i from sched_diag hnext hi]) hP]
      exact hbound (sched next k).2 (sched next k).1 k fun i hi => sched_last k i hi
  obtain ⟨z, hz1, hz2⟩ := (hae.and (ae_eventually_notMem hsum)).exists
  obtain ⟨s, hs⟩ := (hM z).1 hz1
  obtain ⟨k, hk1, hk2⟩ := (hz2.and (eventually_ge_atTop s)).exists
  exact hk1 fun t ht _ => hs t (hk2.trans ((hN.le_apply (x := k)).trans ht))

#print axioms Describability.Bell.stochastic_not_limitVerifiable

/-- For CHSH and GHZ with uniform questions the assumption cannot be verified in the limit. -/
theorem stochastic_unif4_not_limitVerifiable :
    ¬ LimitVerifiableN {z : ℕ → Bool × Bool | Stochastic unif4 z} :=
  stochastic_not_limitVerifiable (fun _ => by simp [unif4]) (by simp [unif4])
    fun _ => by norm_num [unif4]

#print axioms Describability.Bell.stochastic_unif4_not_limitVerifiable

end NotVerifiable

end Describability.Bell
