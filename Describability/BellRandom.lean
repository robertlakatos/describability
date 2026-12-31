import Describability.Bell

/-!
# Bell-type additional assumptions: the status of the assumption on the inputs

In the paper: Section 5.3, third further direction, continued from `Bell.lean`. There the
certification is deterministic, under the assumption that the inputs z are unguessable. Here:

* The assumption cannot be tested from outside: no method, computable or not, settles permanently on
  "yes" exactly on the unguessable sequences (`unguessable_not_limitVerifiable`). It is a genuine
  additional assumption about the judge, of the same status as ¬K in Theorem 2.
* The assumption holds with probability 1 if the questions are drawn independently from a
  distribution that gives every question a positive probability (`unguessable_ae`). Then
  certification holds with probability 1, for all machines at once (`certifies_ae`).
* The purely probabilistic certification, separated from the deterministic one: a local model that
  is fixed independently of the inputs, *computable or not*, loses some round with probability 1
  (`fixed_model_loses_ae`). This is the usual Bell argument; it excludes locality, not
  computability.
* The questions of all rounds must have the same distribution: if the probability of a question
  decreases fast enough, the rule that always guesses it never hits with positive probability
  (`b19_never_hits`, `b19_common_law_needed`).
-/

namespace Describability.Bell

open Set MeasureTheory Filter Topology
open Describability.Interactive (LimitVerifiableN)
open scoped ENNReal

/-! ## Countably many guessing rules -/

-- Auxiliary lemma for the Bell-type model; no separate counterpart in the paper (formalization tool).
theorem countable_rules (Q : Type) [Primcodable Q] :
    Countable {g : List Q → Q // Computable g} := by
  let F : {g : List Q → Q // Computable g} → {f : ℕ → ℕ // Computable f} := fun g =>
    ⟨fun n => (Encodable.decode (α := List Q) n).elim 0 fun l => Encodable.encode (g.1 l), by
      have h1 : Computable₂ fun (_ : ℕ) (l : List Q) => Encodable.encode (g.1 l) :=
        Computable.encode.comp (g.2.comp Computable.snd)
      have h2 : Computable fun n : ℕ => (Encodable.decode n : Option (List Q)) := Computable.decode
      refine (Computable.option_casesOn h2 (Computable.const 0) h1).of_eq fun n => ?_
      cases Encodable.decode (α := List Q) n <;> rfl⟩
  have hF : Function.Injective F := by
    intro g g' h
    apply Subtype.ext
    funext l
    have := congrFun (congrArg Subtype.val h) (Encodable.encode l)
    simpa [F] using this
  exact hF.countable

#print axioms Describability.Bell.countable_rules

/-! ## The assumption cannot be tested -/

section Topology

variable {Q : Type} [TopologicalSpace Q] [DiscreteTopology Q]

-- Auxiliary lemma for the Bell-type model; no separate counterpart in the paper (formalization tool).
theorem isOpen_prefN [Finite Q] (n : ℕ) (P : List Q → Prop) :
    IsOpen {z : ℕ → Q | P (prefN z n)} := by
  have hc : Continuous fun (z : ℕ → Q) (i : Fin n) => z i :=
    continuous_pi fun i => continuous_apply _
  exact (isOpen_discrete {w : Fin n → Q | P (List.ofFn w)}).preimage hc

#print axioms Describability.Bell.isOpen_prefN

omit [DiscreteTopology Q] in
-- Auxiliary lemma for the Bell-type model; no separate counterpart in the paper (formalization tool).
theorem dense_of_extend {A : Set (ℕ → Q)}
    (h : ∀ (x : ℕ → Q) (N : ℕ), ∃ y ∈ A, ∀ i < N, y i = x i) : Dense A := by
  intro x
  choose y hyA hy using h x
  refine mem_closure_of_tendsto (f := y) (b := atTop) ?_ (Eventually.of_forall hyA)
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with N hN
  exact (hy N i hN).symm

#print axioms Describability.Bell.dense_of_extend

end Topology

/-- In the paper: Section 5.3, Bell-type assumption: the assumption on the inputs is not testable.
No method (computable or not) settles permanently on "yes" exactly on the unguessable input
sequences. (Compare Theorem 2 for ¬K.) -/
theorem unguessable_not_limitVerifiable {Q : Type} [Primcodable Q] [Finite Q]
    (hQ : ∃ a b : Q, a ≠ b) : ¬ LimitVerifiableN {z : ℕ → Q | Unguessable z} := by
  rintro ⟨M, hM⟩
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : Countable {g : List Q → Q // Computable g} := countable_rules Q
  have : Nonempty Q := hQ.nonempty
  obtain ⟨a₀⟩ := this
  -- open dense sets: "M says no beyond N", and "the rule g is right once"
  let F : ℕ ⊕ {g : List Q → Q // Computable g} → Set (ℕ → Q) := fun i =>
    Sum.elim (fun N => ⋃ n ≥ N, {z | M (prefN z n) = false})
      (fun g => ⋃ n, {z | z n = g.1 (prefN z n)}) i
  have hFo : ∀ i, IsOpen (F i) := by
    rintro (N | g)
    · exact isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_prefN n fun l => M l = false
    · refine isOpen_iUnion fun n => ?_
      have := isOpen_prefN (Q := Q) (n + 1) fun l => l[n]? = some (g.1 (l.take n))
      convert this using 1
      ext z
      simp only [mem_ofPred_eq, Interactive.getElem?_prefN, take_prefN z (Nat.le_succ n)]
      simp
  have hFd : ∀ i, Dense (F i) := by
    rintro (N | g)
    · -- an eventually constant continuation is computable, so M says "no" on it again and again
      refine dense_of_extend fun x N' => ?_
      let y : ℕ → Q := fun n => (prefN x N').getD n a₀
      have hyc : Computable y :=
        ((Primrec.list_getD a₀).comp (Primrec.const _) Primrec.id).to_comp
      have hy : ¬ ∃ s, ∀ t ≥ s, M (prefN y t) = true := fun h =>
        unguessable_not_computable hQ ((hM y).2 h) hyc
      push Not at hy
      obtain ⟨n, hn, hMn⟩ := hy N
      refine ⟨y, ?_, fun i hi => ?_⟩
      · simp only [F, Sum.elim_inl, mem_iUnion, mem_ofPred_eq]
        exact ⟨n, hn, by simpa using hMn⟩
      · simp [y, List.getD_eq_getElem?_getD, Interactive.getElem?_prefN, hi]
    · refine dense_of_extend fun x N => ?_
      let y : ℕ → Q := fun n => if n < N then x n else g.1 (prefN x N)
      have hp : prefN y N = prefN x N := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp [prefN, y]
      refine ⟨y, mem_iUnion.2 ⟨N, ?_⟩, fun i hi => by simp [y, hi]⟩
      simp only [mem_ofPred_eq, hp]
      simp [y]
  have : Nonempty (ℕ → Q) := ⟨fun _ => a₀⟩
  obtain ⟨z, hz⟩ := (dense_iInter_of_isOpen hFo hFd).nonempty
  rw [mem_iInter] at hz
  have hzU : Unguessable z := fun g hg => by
    simpa [F] using hz (Sum.inr ⟨g, hg⟩)
  obtain ⟨s, hs⟩ := (hM z).1 hzU
  have h := hz (Sum.inl s)
  simp only [F, Sum.elim_inl, mem_iUnion, mem_ofPred_eq] at h
  obtain ⟨n, hn, hno⟩ := h
  rw [hs n hn] at hno
  exact Bool.noConfusion hno

#print axioms Describability.Bell.unguessable_not_limitVerifiable

/-! ## Random inputs -/

section Random

variable {Q : Type} [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]

/-- The law of independent questions with the common distribution ν. -/
noncomputable def drawn (ν : Measure Q) [IsProbabilityMeasure ν] : Measure (ℕ → Q) :=
  Measure.infinitePi fun _ : ℕ => ν

instance (ν : Measure Q) [IsProbabilityMeasure ν] : IsProbabilityMeasure (drawn ν) := by
  unfold drawn; infer_instance

/-- The input sequences on which the rule g is wrong in the first n rounds. -/
def Avoids (g : List Q → Q) (n : ℕ) : Set (ℕ → Q) := {z | ∀ i < n, z i ≠ g (prefN z i)}

omit [Finite Q] in
-- Auxiliary lemma for the Bell-type model; no separate counterpart in the paper (formalization tool).
/-- The probability of a given initial segment w followed by a question in T. -/
theorem drawn_box (ν : Measure Q) [IsProbabilityMeasure ν] (n : ℕ) (w : Fin n → Q) {T : Set Q}
    (hT : MeasurableSet T) :
    drawn ν {z | (∀ i : Fin n, z i = w i) ∧ z n ∈ T} = (∏ i : Fin n, ν {w i}) * ν T := by
  let t : ℕ → Set Q := fun i => if h : i < n then {w ⟨i, h⟩} else T
  have e : {z : ℕ → Q | (∀ i : Fin n, z i = w i) ∧ z n ∈ T} =
      Set.pi (Finset.range (n + 1) : Set ℕ) t := by
    ext z
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i < n
      · simp only [t, h, ↓reduceDIte, mem_singleton_iff]; exact h1 ⟨i, h⟩
      · obtain rfl : i = n := by omega
        simp only [t, h, ↓reduceDIte]; exact h2
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have := h i (by omega)
        simpa [t] using this
      · have := h n (by omega)
        simpa [t] using this
  rw [e, drawn, Measure.infinitePi_pi]
  · rw [Finset.prod_range_succ, Finset.prod_range]
    simp [t]
  · intro i _
    by_cases h : i < n
    · simp only [t, h, ↓reduceDIte]; exact measurableSet_singleton _
    · simp only [t, h, ↓reduceDIte]; exact hT

#print axioms Describability.Bell.drawn_box

-- Auxiliary lemma for the Bell-type model; no separate counterpart in the paper (formalization tool).
/-- If every question has probability at least ε, then a rule is wrong in the first n rounds with
probability at most (1 - ε)ⁿ. The rule is arbitrary. -/
theorem drawn_avoids_le (ν : Measure Q) [IsProbabilityMeasure ν] {ε : ℝ≥0∞}
    (hε : ∀ q, ε ≤ ν {q}) (g : List Q → Q) (n : ℕ) :
    drawn ν (Avoids g n) ≤ (1 - ε) ^ n := by
  classical
  have := Fintype.ofFinite Q
  induction n with
  | zero => simpa using prob_le_one
  | succ n ih =>
    -- the words of length n on which g was always wrong
    let good : Finset (Fin n → Q) := Finset.univ.filter fun w =>
      ∀ i : Fin n, w i ≠ g ((List.ofFn w).take i)
    have hw : ∀ (z : ℕ → Q) (i : ℕ), i ≤ n →
        (List.ofFn fun j : Fin n => z j).take i = prefN z i := fun z i hi => take_prefN z hi
    have e1 : Avoids g n = ⋃ w ∈ good, {z | (∀ i : Fin n, z i = w i) ∧ z n ∈ univ} := by
      ext z
      simp only [Avoids, mem_ofPred_eq, mem_iUnion, mem_univ, and_true, exists_prop, good,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨fun j => z j, fun i => by rw [hw z i (by omega)]; exact h i i.2, fun _ => rfl⟩
      · rintro ⟨w, h, hz⟩ i hi
        obtain rfl : w = fun j : Fin n => z j := funext fun j => (hz j).symm
        have := h ⟨i, hi⟩
        rwa [hw z i (by omega)] at this
    have e2 : Avoids g (n + 1) ⊆
        ⋃ w ∈ good, {z | (∀ i : Fin n, z i = w i) ∧ z n ∈ ({g (List.ofFn w)}ᶜ : Set Q)} := by
      intro z h
      simp only [mem_iUnion, exists_prop, good, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j => z j, fun i => ?_, fun _ => rfl, ?_⟩
      · rw [hw z i (by omega)]; exact h i (by omega)
      · exact h n (by omega)
    have hdisj : (good : Set (Fin n → Q)).PairwiseDisjoint
        fun w => {z : ℕ → Q | (∀ i : Fin n, z i = w i) ∧ z n ∈ (univ : Set Q)} := by
      intro w _ w' _ hne
      refine Set.disjoint_left.2 fun z hz hz' => hne (funext fun i => ?_)
      rw [← hz.1 i, ← hz'.1 i]
    have hmeas : ∀ w ∈ good,
        MeasurableSet {z : ℕ → Q | (∀ i : Fin n, z i = w i) ∧ z n ∈ (univ : Set Q)} := by
      intro w _
      simp only [mem_univ, and_true]
      have : {z : ℕ → Q | ∀ i : Fin n, z i = w i} = ⋂ i : Fin n, {z | z i = w i} := by
        ext z; simp
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      have hm : Measurable fun z : ℕ → Q => z (i : ℕ) := measurable_pi_apply _
      exact hm (measurableSet_singleton (w i))
    calc drawn ν (Avoids g (n + 1))
        ≤ ∑ w ∈ good, drawn ν {z | (∀ i : Fin n, z i = w i) ∧
            z n ∈ ({g (List.ofFn w)}ᶜ : Set Q)} :=
          (measure_mono e2).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ w ∈ good, (∏ i : Fin n, ν {w i}) * (1 - ε) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [drawn_box ν n w (measurableSet_singleton _).compl]
          gcongr
          rw [prob_compl_eq_one_sub (measurableSet_singleton _)]
          exact tsub_le_tsub_left (hε _) 1
      _ = drawn ν (Avoids g n) * (1 - ε) := by
          rw [e1, measure_biUnion_finset hdisj hmeas, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [drawn_box ν n w MeasurableSet.univ, measure_univ, mul_one]
      _ ≤ (1 - ε) ^ n * (1 - ε) := by gcongr
      _ = (1 - ε) ^ (n + 1) := (pow_succ _ _).symm

#print axioms Describability.Bell.drawn_avoids_le

/-- An arbitrary guessing rule (computable or not), fixed in advance, is right at least once with
probability 1. -/
theorem rule_hits_ae (ν : Measure Q) [IsProbabilityMeasure ν] (hν : ∀ q, ν {q} ≠ 0)
    (g : List Q → Q) : ∀ᵐ z ∂(drawn ν), ∃ n, z n = g (prefN z n) := by
  have := Fintype.ofFinite Q
  have hne : Nonempty Q := ⟨g []⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q => ν {q}
  have h0 : drawn ν {z | ∀ n, z n ≠ g (prefN z n)} = 0 := by
    refine le_antisymm ?_ bot_le
    have hsub : ∀ n, {z : ℕ → Q | ∀ n, z n ≠ g (prefN z n)} ⊆ Avoids g n :=
      fun n z hz i _ => hz i
    have hle : ∀ n, drawn ν {z | ∀ n, z n ≠ g (prefN z n)} ≤ (1 - ν {q₀}) ^ n := fun n =>
      (measure_mono (hsub n)).trans (drawn_avoids_le ν hq₀ g n)
    have hlt : 1 - ν {q₀} < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hν q₀)
    exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle
  rw [ae_iff]
  simpa only [not_exists] using h0

#print axioms Describability.Bell.rule_hits_ae

/-- In the paper: Section 5.3, Bell-type assumption: if the questions are drawn independently and
every question has a positive probability, then the inputs are unguessable with probability 1. -/
theorem unguessable_ae [Primcodable Q] (ν : Measure Q) [IsProbabilityMeasure ν]
    (hν : ∀ q, ν {q} ≠ 0) : ∀ᵐ z ∂(drawn ν), Unguessable z := by
  have : Countable {g : List Q → Q // Computable g} := countable_rules Q
  have h := ae_all_iff.2 fun g : {g : List Q → Q // Computable g} => rule_hits_ae ν hν g.1
  filter_upwards [h] with z hz g hg using hz ⟨g, hg⟩

#print axioms Describability.Bell.unguessable_ae

variable {S : Type} [Finite S]

/-- In the paper: Section 5.3, Bell-type assumption, random inputs: with probability 1 over the
inputs, *no* local machine model wins every round (one exceptional null set for all machines).
Here the machine may even be chosen after the inputs are known. -/
theorem certifies_ae [Primcodable Q] [Primcodable S] {G : Game S Q} (hG : G.NoPerfect)
    (ν : Measure Q) [IsProbabilityMeasure ν] (hν : ∀ q, ν {q} ≠ 0) :
    ∀ᵐ z ∂(drawn ν), ∀ A : List Q → S, WinsAll G A z → ¬ Computable A := by
  filter_upwards [unguessable_ae ν hν] with z hz A hA using certifies_nonmachine hG hz hA

#print axioms Describability.Bell.certifies_ae

omit [Finite S] in
/-- In the paper: Section 5.3, Bell-type assumption, the purely probabilistic certification: a local
model fixed independently of the inputs, computable or not, wins every round with probability 0.
(This is the usual Bell argument. It excludes every local model, machine or not, but only for one
model fixed in advance; for every single z some local model does win, `local_nonmachine_wins`.) -/
theorem fixed_model_loses_ae {G : Game S Q} (hG : G.NoPerfect) (ν : Measure Q)
    [IsProbabilityMeasure ν] (hν : ∀ q, ν {q} ≠ 0) (A : List Q → S) :
    ∀ᵐ z ∂(drawn ν), ¬ WinsAll G A z := by
  choose bad hbad using hG
  filter_upwards [rule_hits_ae ν hν fun l => bad (A l)] with z ⟨n, hn⟩ hw
  have := hw n
  rw [hn, hbad] at this
  exact Bool.noConfusion this

#print axioms Describability.Bell.fixed_model_loses_ae

end Random

/-! ## The common distribution is needed -/

/-- In the paper: Theorem 19, probabilistic version: “If the probability of some question decreases
fast enough from round to round, then with positive probability the rule that always guesses this
question never hits.” The questions are independent, with the law νs n in round n; “fast enough”
means here that the probabilities of the question q have a sum below 1. Label: elementary. -/
theorem b19_never_hits {Q : Type*} [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (νs : ℕ → Measure Q) [∀ n, IsProbabilityMeasure (νs n)] (q : Q) (h : ∑' n, νs n {q} < 1) :
    0 < Measure.infinitePi νs {z | ∀ n, z n ≠ q} := by
  have hm : ∀ n, MeasurableSet {z : ℕ → Q | z n = q} := fun n =>
    (measurable_pi_apply (X := fun _ : ℕ => Q) n) (measurableSet_singleton q)
  have hn : ∀ n, Measure.infinitePi νs {z | z n = q} = νs n {q} := fun n =>
    (measurePreserving_eval_infinitePi νs n).measure_preimage
      (measurableSet_singleton q).nullMeasurableSet
  have he : {z : ℕ → Q | ∀ n, z n ≠ q} = (⋃ n, {z | z n = q})ᶜ := by ext z; simp
  rw [he, prob_compl_eq_one_sub (MeasurableSet.iUnion hm)]
  refine tsub_pos_of_lt ((measure_iUnion_le _).trans_lt ?_)
  simpa only [hn] using h

#print axioms Describability.Bell.b19_never_hits

/-- In the paper: Theorem 19, probabilistic version: “The condition of a common distribution cannot
be dropped”: there are independent questions with positive probabilities in every round that are
not unguessable with probability 1. Label: elementary. -/
theorem b19_common_law_needed : ∃ (νs : ℕ → Measure Bool) (_ : ∀ n, IsProbabilityMeasure (νs n)),
    (∀ n b, νs n {b} ≠ 0) ∧ ¬ ∀ᵐ z ∂(Measure.infinitePi νs), Unguessable z := by
  let c : ℕ → ℝ≥0∞ := fun n => 2⁻¹ * 2⁻¹ ^ (n + 1)
  have hc : ∀ n, c n < 1 := fun n =>
    (mul_le_of_le_one_right' (pow_le_one₀ zero_le (by simp))).trans_lt (by simp)
  let νs : ℕ → Measure Bool := fun n =>
    c n • Measure.dirac true + (1 - c n) • Measure.dirac false
  have hp : ∀ n, IsProbabilityMeasure (νs n) := fun n =>
    ⟨by simp [νs, add_tsub_cancel_of_le (hc n).le]⟩
  have ht : ∀ n, νs n {true} = c n := fun n => by simp [νs]
  have hf : ∀ n, νs n {false} = 1 - c n := fun n => by simp [νs]
  refine ⟨νs, hp, fun n b => ?_, fun h => ?_⟩
  · cases b with
    | false => rw [hf]; exact (tsub_pos_of_lt (hc n)).ne'
    | true => rw [ht]; simp [c]
  · have h1 : ∑' n, νs n {true} < 1 := by
      simp only [ht, c, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      rw [ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]
      simp
    refine (b19_never_hits νs true h1).ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 h))
    intro hu
    obtain ⟨n, hn⟩ := hu (fun _ => true) (Computable.const true)
    exact hz n hn

#print axioms Describability.Bell.b19_common_law_needed

end Describability.Bell
