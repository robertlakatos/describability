import Describability.BellRandom
import Describability.RandomJudge

/-!
# Noise-tolerant, statistical Bell-type certification

In the paper: Section 4.7 and Section 5.8 (second open question). `Bell.lean` assumes that every
round is won; one lost round and the theorem says nothing. Here only the *rate* of won rounds
counts. The model is that of `Bell.lean`: a local model maps the past questions to a table of
answers for the round.

**Notions.** ν is the intended distribution of the questions (weights ν(q)).
* `value G ν`: the classical value c(G, ν), the largest expected win of a table (3/4 for CHSH and GHZ
  with uniform questions, `chsh_value`, `ghz_value`).
* `Stochastic ν z`: for every computable guessing rule g, which names a *set* of questions for the
  next round, the number of hits in n rounds is at least the expected number, up to an error o(n).
  Equivalently (hits - expected)/n → 0 (`stochastic_iff_tendsto`).

**On the definition.** Selection rules as in Church (1940) are included: to leave out a round,
guess the empty set. The difference is the normalization: here the error is divided by the number
of all rounds, there by the number of selected rounds. The rate of won rounds is affected only by
the former, and the characterization below is proved for it. How the two notions compare is not
formalized.

**Results.**
1. Certification: if z is ν-stochastic and the upper limit of the rate of won rounds exceeds
   c(G, ν), the local model is not computable (`certify_stat`).
2. Exactness: for CHSH and GHZ with uniform ν a computable local model exceeds 3/4 on z iff z is
   not ν-stochastic (`chsh_stat_iff`, `ghz_stat_iff`; general form `stat_iff_uniform`). For
   non-uniform ν this fails (`BellStatRandom.lean`); what holds for every ν is `stat_iff_guess`: a
   computable model exceeds the classical value iff some computable rule that names *one* question
   has a hit rate with lower limit below the smallest weight.
3. If every weight is positive, the assumption is stronger than "unguessable"; if no weight is 1,
   its price is the same: the inputs are not computable (`stochastic_unguessable`, `stochastic_not_computable`).
4. Observability: "the lower limit of the rate exceeds c" is effectively verifiable in the limit
   (`rate_effLimitVerifiable`), not refutable in the limit (`rate_not_limitRefutable`), so neither
   surely verifiable nor surely refutable (`rate_not_surely`). With the upper limit it is not
   even verifiable in the limit (`rateSup_not_limitVerifiable`). "Every round is won" is surely
   refutable and hence *also* verifiable in the limit (`wins_effLimitVerifiable`).
5. Probability: `BellStatRandom.lean`.

That quantum devices reach the rate cos²(π/8) ≈ 0.854 in CHSH, and no more (Tsirelson 1980), is
cited, not formalized.
-/

namespace Describability.Bell

open Set Filter Topology
open Describability.Interactive (LimitVerifiableN SurelyVerifiableN)
open Describability.RandomJudge (sigmaM sigmaM_spec computable_sigmaM effLimit_of_effRefutable)

/-! ## Limits of rates -/

section Limits

variable {u : ℕ → ℝ}

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem lt_limsup_rate (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) (c : ℝ) :
    c < limsup u atTop ↔ ∃ ε > 0, ∃ᶠ n in atTop, c + ε ≤ u n := by
  constructor
  · intro h
    refine ⟨(limsup u atTop - c) / 2, by linarith, ?_⟩
    have := frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_of_le atTop h0) (show (c + limsup u atTop) / 2 < limsup u atTop by linarith)
    exact this.mono fun n hn => by linarith
  · rintro ⟨ε, hε, h⟩
    have := le_limsup_of_frequently_le h (isBoundedUnder_of ⟨1, h1⟩)
    linarith

#print axioms Describability.Bell.lt_limsup_rate

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem liminf_rate_lt (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) (c : ℝ) :
    liminf u atTop < c ↔ ∃ ε > 0, ∃ᶠ n in atTop, u n ≤ c - ε := by
  constructor
  · intro h
    refine ⟨(c - liminf u atTop) / 2, by linarith, ?_⟩
    have := frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_of_le atTop h1) (show liminf u atTop < (c + liminf u atTop) / 2 by linarith)
    exact this.mono fun n hn => by linarith
  · rintro ⟨ε, hε, h⟩
    have := liminf_le_of_frequently_le h (isBoundedUnder_of ⟨0, h0⟩)
    linarith

#print axioms Describability.Bell.liminf_rate_lt

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem lt_liminf_rate (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1) (c : ℝ) :
    c < liminf u atTop ↔ ∃ ε > 0, ∀ᶠ n in atTop, c + ε ≤ u n := by
  constructor
  · intro h
    refine ⟨(liminf u atTop - c) / 2, by linarith, ?_⟩
    have := eventually_lt_of_lt_liminf
      (show (c + liminf u atTop) / 2 < liminf u atTop by linarith) (isBoundedUnder_of ⟨0, h0⟩)
    exact this.mono fun n hn => by linarith
  · rintro ⟨ε, hε, h⟩
    have := le_liminf_of_le (isCoboundedUnder_ge_of_le atTop h1) h
    linarith

#print axioms Describability.Bell.lt_liminf_rate

end Limits

/-! ## Stochastic inputs -/

section Stochastic

variable {Q : Type} [Fintype Q]

/-- The ν-weight of a set of questions. -/
def weight (ν : Q → ℝ) (P : Q → Bool) : ℝ := ∑ q, if P q = true then ν q else 0

omit [Fintype Q] in
/-- The number of hits in the first n rounds of a rule g that names a set of questions for the next
round. -/
def hits (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if g (prefN z i) (z i) = true then 1 else 0

/-- The expected number of hits: the sum of the weights of the named sets. -/
def expected (ν : Q → ℝ) (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, weight ν (g (prefN z i))

/-- The inputs z are ν-stochastic for computable guessers: every computable rule that names a set of
questions for the next round has, up to o(n), at least the expected number of hits. -/
def Stochastic [Primcodable Q] (ν : Q → ℝ) (z : ℕ → Q) : Prop :=
  ∀ g : List Q → Q → Bool, Computable₂ g → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    expected ν g z n - ε * n ≤ hits g z n

/-- The classical value c(G, ν): the largest expected win of a local table. -/
noncomputable def value {S : Type} (G : Game S Q) (ν : Q → ℝ) : ℝ := ⨆ s, weight ν (G.win s)

/-- The rate of won rounds of the local model A in the first n rounds on the inputs z. -/
noncomputable def winRate {S Q : Type} (G : Game S Q) (A : List Q → S) (z : ℕ → Q) (n : ℕ) : ℝ :=
  hits (fun l q => G.win (A l) q) z n / n

/-- The hit rate of a rule that names a single question. -/
noncomputable def hitRate {Q : Type} [DecidableEq Q] (g : List Q → Q) (z : ℕ → Q) (n : ℕ) : ℝ :=
  hits (fun l q => decide (q = g l)) z n / n

omit [Fintype Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem hits_nonneg (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) : 0 ≤ hits g z n :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

#print axioms Describability.Bell.hits_nonneg

omit [Fintype Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem hits_le (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) : hits g z n ≤ n := by
  have := Finset.sum_le_card_nsmul (Finset.range n)
    (fun i => if g (prefN z i) (z i) = true then (1 : ℝ) else 0) 1
    fun i _ => by split_ifs <;> norm_num
  simpa [hits] using this

#print axioms Describability.Bell.hits_le

omit [Fintype Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem rate_mem (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) :
    0 ≤ hits g z n / n ∧ hits g z n / n ≤ 1 :=
  ⟨div_nonneg (hits_nonneg g z n) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (hits_le g z n) (Nat.cast_nonneg n)⟩

#print axioms Describability.Bell.rate_mem

omit [Fintype Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem hits_not (g : List Q → Q → Bool) (z : ℕ → Q) (n : ℕ) :
    hits (fun l q => !g l q) z n = n - hits g z n := by
  rw [eq_sub_iff_add_eq, hits, hits, ← Finset.sum_add_distrib]
  have : ∀ i ∈ Finset.range n, ((if (!g (prefN z i) (z i)) = true then (1 : ℝ) else 0) +
      if g (prefN z i) (z i) = true then 1 else 0) = 1 := fun i _ => by
    cases g (prefN z i) (z i) <;> simp
  rw [Finset.sum_congr rfl this]
  simp

#print axioms Describability.Bell.hits_not

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem weight_not {ν : Q → ℝ} (hν : ∑ q, ν q = 1) (P : Q → Bool) :
    weight ν (fun q => !P q) = 1 - weight ν P := by
  rw [eq_sub_iff_add_eq, weight, weight, ← Finset.sum_add_distrib, ← hν]
  exact Finset.sum_congr rfl fun q _ => by cases P q <;> simp

#print axioms Describability.Bell.weight_not

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem expected_not {ν : Q → ℝ} (hν : ∑ q, ν q = 1) (g : List Q → Q → Bool) (z : ℕ → Q)
    (n : ℕ) : expected ν (fun l q => !g l q) z n = n - expected ν g z n := by
  simp only [expected, weight_not hν, Finset.sum_sub_distrib]
  simp

#print axioms Describability.Bell.expected_not

variable [Primcodable Q]

/-- For stochastic inputs the error is o(n) in both directions (apply the definition to the
complementary sets). -/
theorem Stochastic.abs_le {ν : Q → ℝ} (hν : ∑ q, ν q = 1) {z : ℕ → Q} (hz : Stochastic ν z)
    {g : List Q → Q → Bool} (hg : Computable₂ g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |hits g z n - expected ν g z n| ≤ ε * n := by
  have hnot : Computable₂ fun (l : List Q) (q : Q) => !g l q :=
    (Primrec.dom_bool _).to_comp.comp hg
  filter_upwards [hz g hg ε hε, hz _ hnot ε hε] with n h1 h2
  rw [hits_not, expected_not hν] at h2
  rw [_root_.abs_le]
  constructor <;> linarith

#print axioms Describability.Bell.Stochastic.abs_le

/-- In the paper: Section 4.7, statistical certification, the assumption on the inputs in another
form: for every computable rule the average error tends to 0. -/
theorem stochastic_iff_tendsto {ν : Q → ℝ} (hν : ∑ q, ν q = 1) (z : ℕ → Q) :
    Stochastic ν z ↔ ∀ g : List Q → Q → Bool, Computable₂ g →
      Tendsto (fun n : ℕ => (hits g z n - expected ν g z n) / n) atTop (𝓝 0) := by
  constructor
  · intro hz g hg
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.abs_le hν hg (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    have := hN n hn.le
    nlinarith
  · intro h g hg ε hε
    have := (h g hg).eventually (lt_mem_nhds (show -ε < 0 by linarith))
    filter_upwards [this, eventually_gt_atTop 0] with n h1 hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hpos] at h1
    linarith

#print axioms Describability.Bell.stochastic_iff_tendsto

variable [DecidableEq Q]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem computable_eq_guess {g : List Q → Q} (hg : Computable g) :
    Computable₂ fun (l : List Q) (q : Q) => decide (q = g l) :=
  (Primrec.dom_finite fun p : Q × Q => decide (p.1 = p.2)).to_comp.comp
    (Computable.pair Computable.snd (hg.comp Computable.fst))

#print axioms Describability.Bell.computable_eq_guess

omit [Primcodable Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem weight_single (ν : Q → ℝ) (a : Q) : weight ν (fun q => decide (q = a)) = ν a := by
  simp [weight]

#print axioms Describability.Bell.weight_single

/-- The inputs determine the distribution: z is stochastic for at most one ν. -/
theorem stochastic_unique {ν ν' : Q → ℝ} (hν : ∑ q, ν q = 1) (hν' : ∑ q, ν' q = 1) {z : ℕ → Q}
    (h : Stochastic ν z) (h' : Stochastic ν' z) : ν = ν' := by
  funext a
  by_contra hne
  have hpos : 0 < |ν a - ν' a| := abs_pos.2 (sub_ne_zero.2 hne)
  have hg := computable_eq_guess (Q := Q) (Computable.const a)
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := (((h.abs_le hν hg (show 0 < |ν a - ν' a| / 4 by positivity)).and
    (h'.abs_le hν' hg (show 0 < |ν a - ν' a| / 4 by positivity))).and
      (eventually_gt_atTop 0)).exists
  have hpos' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ μ : Q → ℝ, expected μ (fun (_ : List Q) q => decide (q = a)) z n = n * μ a := by
    intro μ; simp [expected, weight_single]
  rw [e] at h1 h2
  have h3 : |(n : ℝ) * ν a - n * ν' a| = n * |ν a - ν' a| := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos']
  have h4 := abs_sub_le ((n : ℝ) * ν a)
    (hits (fun (_ : List Q) q => decide (q = a)) z n) (n * ν' a)
  rw [abs_sub_comm _ ((n : ℝ) * ν a)] at h1
  nlinarith [mul_pos hpos' hpos]

#print axioms Describability.Bell.stochastic_unique

/-- In the paper: Section 4.7, statistical certification: the statistical assumption implies the
assumption of the noiseless theorem, if every question has a positive weight. -/
theorem stochastic_unguessable {ν : Q → ℝ} (hν : ∀ q, 0 < ν q) {z : ℕ → Q}
    (hz : Stochastic ν z) : Unguessable z := by
  intro g hg
  by_contra hne
  push Not at hne
  have : Nonempty Q := ⟨z 0⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min ν
  obtain ⟨n, h1, hn⟩ := ((hz _ (computable_eq_guess hg) (ν q₀ / 2) (half_pos (hν q₀))).and
    (eventually_gt_atTop 0)).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : hits (fun l q => decide (q = g l)) z n = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [hne i]
  have h2 : n * ν q₀ ≤ expected ν (fun l q => decide (q = g l)) z n := by
    have := Finset.card_nsmul_le_sum (Finset.range n)
      (fun i => weight ν fun q => decide (q = g (prefN z i))) (ν q₀)
      fun i _ => by rw [weight_single]; exact hq₀ _
    simpa [expected] using this
  rw [h0] at h1
  nlinarith [mul_pos hpos (hν q₀)]

#print axioms Describability.Bell.stochastic_unguessable

/-- In the paper: Section 4.7, statistical certification, the price of the assumption (the
counterpart of Theorem 19(d)): if no question has weight 1, stochastic inputs are not computable. A
judge who chooses the questions by a machine cannot satisfy the assumption. -/
theorem stochastic_not_computable {ν : Q → ℝ} (hν : ∑ q, ν q = 1) (h1 : ∀ q, ν q < 1)
    {z : ℕ → Q} (hz : Stochastic ν z) : ¬ Computable z := by
  intro hc
  have : Nonempty Q := ⟨z 0⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_max ν
  have hg : Computable₂ fun (l : List Q) (q : Q) => !decide (q = z l.length) :=
    (Primrec.dom_bool _).to_comp.comp (computable_eq_guess (hc.comp Computable.list_length))
  have hδ : 0 < 1 - ν q₀ := sub_pos.2 (h1 q₀)
  obtain ⟨n, h2, hn⟩ := ((hz _ hg _ (half_pos hδ)).and (eventually_gt_atTop 0)).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : hits (fun (l : List Q) (q : Q) => !decide (q = z l.length)) z n = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  have h3 : n * (1 - ν q₀) ≤
      expected ν (fun (l : List Q) (q : Q) => !decide (q = z l.length)) z n := by
    have := Finset.card_nsmul_le_sum (Finset.range n)
      (fun i => weight ν fun q => !decide (q = z (prefN z i).length)) (1 - ν q₀)
      fun i _ => by rw [weight_not hν, weight_single]; linarith [hq₀ (z (prefN z i).length)]
    simpa [expected] using this
  rw [h0] at h2
  nlinarith [mul_pos hpos hδ]

#print axioms Describability.Bell.stochastic_not_computable

end Stochastic

/-! ## Certification -/

section Certification

variable {S Q : Type} [Fintype Q] [Finite S]

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem weight_le_value (G : Game S Q) (ν : Q → ℝ) (s : S) : weight ν (G.win s) ≤ value G ν :=
  le_ciSup (Set.finite_range fun s => weight ν (G.win s)).bddAbove s

#print axioms Describability.Bell.weight_le_value

variable [Primcodable S] [Primcodable Q]

/-- In the paper: Section 4.7, statistical certification. Assumptions: the devices follow a local
model A; the inputs z are ν-stochastic. If the upper limit of the rate of won rounds exceeds the
classical value c(G, ν), then A is not computable: the devices are not machines. No single round has
to be won, any excess over c(G, ν) that keeps recurring suffices. The conclusion holds for every
single run. -/
theorem certify_stat {G : Game S Q} {ν : Q → ℝ} {z : ℕ → Q} (hν : ∑ q, ν q = 1)
    (hz : Stochastic ν z) {A : List Q → S} (hA : value G ν < limsup (winRate G A z) atTop) :
    ¬ Computable A := by
  intro hc
  have hg : Computable₂ fun (l : List Q) (q : Q) => G.win (A l) q :=
    (Primrec.dom_finite fun p : S × Q => G.win p.1 p.2).to_comp.comp
      (Computable.pair (hc.comp Computable.fst) Computable.snd)
  obtain ⟨ε, hε, hf⟩ := (lt_limsup_rate (fun n => (rate_mem _ z n).1)
    (fun n => (rate_mem _ z n).2) _).1 hA
  obtain ⟨n, h1, h2, hn⟩ := (hf.and_eventually
    ((hz.abs_le hν hg (half_pos hε)).and (eventually_gt_atTop 0))).exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hpos] at h1
  have h3 : expected ν (fun l q => G.win (A l) q) z n ≤ n * value G ν := by
    have := Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => weight ν (G.win (A (prefN z i)))) (value G ν)
      fun i _ => weight_le_value G ν _
    simpa [expected] using this
  have h4 := (_root_.abs_le.1 h2).2
  nlinarith [mul_pos hpos hε]

#print axioms Describability.Bell.certify_stat

end Certification

/-! ## Exactness of the assumption -/

section Exact

variable {S Q : Type} [Fintype Q] [Finite S]

/-- For a game in which every table loses somewhere, but may lose on a single question of our
choice, the classical value is 1 minus the smallest weight. -/
theorem value_critical {G : Game S Q} (hG : G.NoPerfect) (hc : G.Critical) {ν : Q → ℝ}
    (h0 : ∀ q, 0 ≤ ν q) (hν : ∑ q, ν q = 1) {q₀ : Q} (hq₀ : ∀ q, ν q₀ ≤ ν q) :
    value G ν = 1 - ν q₀ := by
  classical
  obtain ⟨s₀, hs₀⟩ := hc q₀
  have : Nonempty S := ⟨s₀⟩
  apply le_antisymm
  · refine ciSup_le fun s => ?_
    obtain ⟨q, hq⟩ := hG s
    have h1 : weight ν (fun q' => decide (q' = q)) ≤ weight ν (fun q' => !G.win s q') := by
      refine Finset.sum_le_sum fun q' _ => ?_
      by_cases h : q' = q
      · subst h; simp [hq]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact h0 q'
        · exact le_rfl
    rw [weight_single, weight_not hν] at h1
    linarith [hq₀ q]
  · refine le_trans (le_of_eq ?_) (weight_le_value G ν s₀)
    have hlose : G.win s₀ q₀ = false := by
      obtain ⟨q, hq⟩ := hG s₀
      by_cases h : q = q₀
      · rwa [← h]
      · rw [hs₀ q h] at hq; exact Bool.noConfusion hq
    have : G.win s₀ = fun q => !decide (q = q₀) := by
      funext q
      by_cases h : q = q₀
      · simp [h, hlose]
      · simp [h, hs₀ q h]
    rw [this, weight_not hν, weight_single]

#print axioms Describability.Bell.value_critical

variable [Primcodable S] [Primcodable Q] [DecidableEq Q]

omit [Fintype Q] in
/-- In the paper: Section 4.7, statistical certification, exact condition for every distribution:
in a game as in `localMachine_iff`, a computable local model exceeds 1 - m (for the smallest weight
m this is the classical value, `value_critical`) on z iff some computable rule that names a single
question has a hit rate whose lower limit is below m. -/
theorem stat_iff_guess [Finite Q] {G : Game S Q} (hG : G.NoPerfect) (hc : G.Critical) (z : ℕ → Q)
    (m : ℝ) : (∃ A : List Q → S, Computable A ∧ 1 - m < limsup (winRate G A z) atTop) ↔
      ∃ g : List Q → Q, Computable g ∧ liminf (hitRate g z) atTop < m := by
  have hR := fun (g : List Q → Q → Bool) => lt_limsup_rate
    (fun n => (rate_mem g z n).1) (fun n => (rate_mem g z n).2)
  have hL := fun (g : List Q → Q → Bool) => liminf_rate_lt
    (fun n => (rate_mem g z n).1) (fun n => (rate_mem g z n).2)
  constructor
  · rintro ⟨A, hA, h⟩
    choose bad hbad using hG
    refine ⟨fun l => bad (A l), (Primrec.dom_finite bad).to_comp.comp hA, ?_⟩
    obtain ⟨ε, hε, hf⟩ := (hR _ _).1 h
    refine (hL _ _).2 ⟨ε, hε, (hf.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_⟩
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn.2
    have h1 := hn.1
    rw [le_div_iff₀ hpos] at h1
    rw [div_le_iff₀ hpos]
    have h2 : hits (fun l q => decide (q = bad (A l))) z n ≤
        hits (fun l q => !G.win (A l) q) z n := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : z i = bad (A (prefN z i))
      · simp [h, hbad]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    rw [hits_not] at h2
    linarith
  · rintro ⟨g, hg, h⟩
    choose tab htab using hc
    refine ⟨fun l => tab (g l), (Primrec.dom_finite tab).to_comp.comp hg, ?_⟩
    obtain ⟨ε, hε, hf⟩ := (hL _ _).1 h
    refine (hR _ _).2 ⟨ε, hε, (hf.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_⟩
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn.2
    have h1 := hn.1
    rw [div_le_iff₀ hpos] at h1
    rw [le_div_iff₀ hpos]
    have h2 : hits (fun l q => !decide (q = g l)) z n ≤
        hits (fun l q => G.win (tab (g l)) q) z n := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : z i = g (prefN z i)
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
      · simp [h, htab _ _ h]
    rw [hits_not] at h2
    linarith

#print axioms Describability.Bell.stat_iff_guess

omit [DecidableEq Q] [Primcodable Q] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- For uniform weights the errors of the single questions sum to 0 in every round. -/
theorem sum_uniform (P : Q → Bool) (a : Q) [DecidableEq Q] :
    (if P a = true then (1 : ℝ) else 0) - weight (fun _ => 1 / (Fintype.card Q : ℝ)) P =
      ∑ q, if P q = true then ((if a = q then (1 : ℝ) else 0) - 1 / Fintype.card Q) else 0 := by
  have h1 : (if P a = true then (1 : ℝ) else 0) =
      ∑ q, if P q = true then (if a = q then (1 : ℝ) else 0) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  rw [h1, weight, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp

#print axioms Describability.Bell.sum_uniform

omit [Finite S] [Primcodable S] in
-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- If the inputs are not stochastic for the uniform distribution, some computable rule naming a
single question falls short of the rate 1/|Q| again and again. In the rounds selected by the bad
rule guess a fixed question a, in the other rounds a fixed question b. -/
theorem guess_of_not_stochastic {z : ℕ → Q}
    (hz : ¬ Stochastic (fun _ : Q => 1 / (Fintype.card Q : ℝ)) z) :
    ∃ g : List Q → Q, Computable g ∧
      liminf (hitRate g z) atTop < 1 / (Fintype.card Q : ℝ) := by
  have : Nonempty Q := ⟨z 0⟩
  set k : ℝ := (Fintype.card Q : ℝ)
  have hk : 0 < k := by simp only [k]; exact_mod_cast Fintype.card_pos
  simp only [Stochastic] at hz
  push Not at hz
  obtain ⟨g, hg, ε, hε, hf⟩ := hz
  -- errors of the question q in the rounds selected by q
  let T : Q → ℕ → ℝ := fun q n => ∑ i ∈ Finset.range n,
    if g (prefN z i) q = true then ((if z i = q then (1 : ℝ) else 0) - 1 / k) else 0
  let T' : Q → Q → ℕ → ℝ := fun q b n => ∑ i ∈ Finset.range n,
    if g (prefN z i) q = true then 0 else ((if z i = b then (1 : ℝ) else 0) - 1 / k)
  have hT : ∀ n, hits g z n - expected (fun _ : Q => 1 / k) g z n = ∑ q, T q n := by
    intro n
    simp only [T]
    rw [Finset.sum_comm, hits, expected, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sum_uniform (g (prefN z i)) (z i)
  have hT' : ∀ q n, ∑ b, T' q b n = 0 := by
    intro q n
    simp only [T']
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · simp
    · rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      show 1 - k * (1 / k) = 0
      field_simp; ring
  -- pigeonhole over the finitely many pairs (a, b)
  have hf' : ∃ᶠ n : ℕ in atTop, ∃ p : Q × Q, T p.1 n + T' p.1 p.2 n ≤ -(ε / k) * n := by
    refine hf.mono fun n hn => ?_
    have h1 : ∑ q, T q n < ∑ _q : Q, -(ε / k) * n := by
      rw [← hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card Q : ℝ) * (-(ε / k) * n) = -(ε * n) := by
        show k * (-(ε / k) * n) = _
        field_simp
      rw [this]
      have hn' : hits g z n < expected (fun _ : Q => 1 / k) g z n - ε * n := by simpa using hn
      linarith
    obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt h1
    obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset Q))
      (f := fun b => T' a b n) (g := fun _ => 0) Finset.univ_nonempty (by simp [hT'])
    exact ⟨(a, b), by linarith⟩
  have : ∃ p : Q × Q, ∃ᶠ n : ℕ in atTop, T p.1 n + T' p.1 p.2 n ≤ -(ε / k) * n := by
    by_contra hcon
    push Not at hcon
    refine hf' ((eventually_all.2 hcon).mono fun n hn => ?_)
    push Not
    exact hn
  obtain ⟨⟨a, b⟩, hab⟩ := this
  refine ⟨fun l => bif g l a then a else b, ?_, ?_⟩
  · exact Computable.cond (hg.comp Computable.id (Computable.const a)) (Computable.const a)
      (Computable.const b)
  · refine (liminf_rate_lt (fun n => (rate_mem _ z n).1) (fun n => (rate_mem _ z n).2) _).2
      ⟨ε / k, by positivity, (hab.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_⟩
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn.2
    rw [div_le_iff₀ hpos]
    have e : hits (fun l q => decide (q = bif g l a then a else b)) z n - n * (1 / k) =
        T a n + T' a b n := by
      simp only [T, T', hits]
      rw [← Finset.sum_add_distrib]
      have : (n : ℝ) * (1 / k) = ∑ _i ∈ Finset.range n, 1 / k := by simp
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Bool.eq_false_or_eq_true (g (prefN z i) a) with h | h <;> simp [h]
    have := hn.1
    simp only at this
    linarith

#print axioms Describability.Bell.guess_of_not_stochastic

/-- In the paper: Section 4.7, statistical certification, exactness of the assumption, the
counterpart of Theorem 19(b): for a game as in `localMachine_iff` with uniform questions, a
computable local model exceeds the classical value on z (upper limit of the rate) iff z is not
stochastic for the uniform distribution. -/
theorem stat_iff_uniform {G : Game S Q} (hG : G.NoPerfect) (hc : G.Critical) (z : ℕ → Q) :
    (∃ A : List Q → S, Computable A ∧ value G (fun _ => 1 / (Fintype.card Q : ℝ)) <
      limsup (winRate G A z) atTop) ↔ ¬ Stochastic (fun _ => 1 / (Fintype.card Q : ℝ)) z := by
  have : Nonempty Q := ⟨z 0⟩
  have hk : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ _q : Q, 1 / (Fintype.card Q : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  constructor
  · rintro ⟨A, hA, h⟩ hz
    exact certify_stat hsum hz h hA
  · intro hz
    rw [value_critical hG hc (fun _ => by positivity) hsum (q₀ := z 0) fun _ => le_rfl]
    exact (stat_iff_guess hG hc z _).2 (guess_of_not_stochastic hz)

#print axioms Describability.Bell.stat_iff_uniform

end Exact

/-! ## CHSH and GHZ -/

section Games

/-- The uniform distribution on the four questions of CHSH and GHZ. -/
noncomputable def unif4 : Bool × Bool → ℝ := fun _ => 1 / 4

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem unif4_eq : unif4 = fun _ => 1 / (Fintype.card (Bool × Bool) : ℝ) := by
  funext q; simp [unif4]

#print axioms Describability.Bell.unif4_eq

/-- The classical value of CHSH with uniform questions is 3/4. -/
theorem chsh_value : value chsh unif4 = 3 / 4 := by
  rw [value_critical chsh_noPerfect chsh_critical (fun _ => by simp [unif4]) (by simp [unif4])
    (q₀ := (false, false)) fun _ => le_rfl]
  norm_num [unif4]

#print axioms Describability.Bell.chsh_value

/-- The classical value of the GHZ game with uniform questions is 3/4. -/
theorem ghz_value : value ghz unif4 = 3 / 4 := by
  rw [value_critical ghz_noPerfect ghz_critical (fun _ => by simp [unif4]) (by simp [unif4])
    (q₀ := (false, false)) fun _ => le_rfl]
  norm_num [unif4]

#print axioms Describability.Bell.ghz_value

/-- In the paper: Section 4.7, statistical certification for CHSH: separated devices that win more
than 3/4 of the rounds again and again (upper limit), on stochastic inputs, are not machines. The
quantum rate cos²(π/8) ≈ 0.854 lies above this threshold. -/
theorem chsh_certify_stat {z : ℕ → Bool × Bool} (hz : Stochastic unif4 z)
    {A : List (Bool × Bool) → (Bool × Bool) × (Bool × Bool)}
    (hA : 3 / 4 < limsup (winRate chsh A z) atTop) : ¬ Computable A :=
  certify_stat (by simp [unif4]) hz (by rwa [chsh_value])

#print axioms Describability.Bell.chsh_certify_stat

/-- In the paper: Section 4.7, statistical certification for CHSH, exact form: a computable local
model whose rate of won rounds has an upper limit above 3/4 on z exists iff z is not
stochastic. -/
theorem chsh_stat_iff (z : ℕ → Bool × Bool) :
    (∃ A, Computable A ∧ 3 / 4 < limsup (winRate chsh A z) atTop) ↔ ¬ Stochastic unif4 z := by
  have h := stat_iff_uniform chsh_noPerfect chsh_critical z
  rwa [← unif4_eq, chsh_value] at h

#print axioms Describability.Bell.chsh_stat_iff

/-- In the paper: Section 4.7, statistical certification for GHZ, exact form. -/
theorem ghz_stat_iff (z : ℕ → Bool × Bool) :
    (∃ A, Computable A ∧ 3 / 4 < limsup (winRate ghz A z) atTop) ↔ ¬ Stochastic unif4 z := by
  have h := stat_iff_uniform ghz_noPerfect ghz_critical z
  rwa [← unif4_eq, ghz_value] at h

#print axioms Describability.Bell.ghz_stat_iff

end Games

/-! ## What the judge can observe -/

section Observable

variable {T : Type}

/-- The rate of won rounds in a transcript y; `w` decides from one round (question and answers)
whether it is won. -/
noncomputable def rate (w : T → Bool) (y : ℕ → T) (n : ℕ) : ℝ := hits (fun _ t => w t) y n / n

/-- The number of won rounds in a finite transcript. -/
def wins (w : T → Bool) (l : List T) : ℕ := l.countP w

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem hits_eq_wins (w : T → Bool) (y : ℕ → T) (n : ℕ) :
    hits (fun _ t => w t) y n = wins w (prefN y n) := by
  induction n with
  | zero => simp [hits, wins, prefN]
  | succ n ih =>
    have e : hits (fun _ t => w t) y (n + 1) =
        hits (fun _ t => w t) y n + if w (y n) = true then 1 else 0 := Finset.sum_range_succ _ _
    rw [e, ih, wins, wins, prefN_succ, List.countP_append]
    cases h : w (y n) <;> simp [h]

#print axioms Describability.Bell.hits_eq_wins

/-- "From N on the rate is at least c + 1/(k+1)", c = a/(b+1), as far as l shows. -/
def rateCond (w : T → Bool) (a b N k : ℕ) (l : List T) : Bool :=
  decide (l.length ≤ N) || decide (l.length * (a * (k + 1) + (b + 1)) ≤
    wins w l * ((b + 1) * (k + 1)))

/-- In the paper: Section 4.7, statistical certification, what the judge can observe: "the lower
limit of the rate of won rounds exceeds c" (c rational) is effectively verifiable in the limit. -/
theorem rate_effLimitVerifiable [Primcodable T] [Inhabited T] {w : T → Bool} (hw : Computable w)
    (a b : ℕ) : EffLimitVerifiableN {y : ℕ → T | (a : ℝ) / (b + 1) < liminf (rate w y) atTop} := by
  refine ⟨sigmaM fun i l => rateCond w a b i.unpair.1 i.unpair.2 l,
    (computable_sigmaM (β := Unit) (R := fun _ i l => rateCond w a b i.unpair.1 i.unpair.2 l)
      ?_).comp (Computable.const ()) Computable.id, fun y => ?_⟩
  · have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
    have hl : Primrec fun p : Unit × ℕ × List T => p.2.2.length :=
      Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
    have hN : Primrec fun p : Unit × ℕ × List T => p.2.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
    have hk : Primrec fun p : Unit × ℕ × List T => p.2.1.unpair.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
    have hc : Computable fun p : Unit × ℕ × List T => wins w p.2.2 :=
      CantorSpace.computable_list_countP (f := fun p : Unit × ℕ × List T => p.2.2)
        (p := fun _ t => w t) (Computable.snd.comp Computable.snd) (hw.comp Computable.snd)
    have h1 : Primrec fun p : Unit × ℕ × List T =>
        p.2.2.length * (a * (p.2.1.unpair.2 + 1) + (b + 1)) :=
      Primrec.nat_mul.comp hl (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) hk)
        (Primrec.const (b + 1)))
    have h2 : Computable fun p : Unit × ℕ × List T =>
        wins w p.2.2 * ((b + 1) * (p.2.1.unpair.2 + 1)) :=
      (Primrec.nat_mul.to_comp.comp hc
        (Primrec.nat_mul.comp (Primrec.const (b + 1)) hk).to_comp).of_eq fun _ => rfl
    exact (hor.comp (Primrec.nat_le.decide.comp hl hN).to_comp
      (Primrec.nat_le.decide.to_comp.comp h1.to_comp h2)).of_eq fun _ => rfl
  · rw [sigmaM_spec, mem_ofPred_eq, lt_liminf_rate (u := rate w y) (fun n => (rate_mem _ y n).1)
      (fun n => (rate_mem _ y n).2)]
    have key : ∀ N k n : ℕ, rateCond w a b N k (prefN y n) = true ↔
        n ≤ N ∨ (n : ℝ) * ((a : ℝ) / (b + 1) + 1 / (k + 1)) ≤ hits (fun _ t => w t) y n := by
      intro N k n
      rw [rateCond, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, length_prefN,
        hits_eq_wins]
      refine or_congr_right ?_
      have e : (n : ℝ) * ((a : ℝ) / (b + 1) + 1 / (k + 1)) =
          (n * (a * (k + 1) + (b + 1))) / ((b + 1) * (k + 1)) := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      exact_mod_cast Iff.rfl
    constructor
    · rintro ⟨ε, hε, h⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨Nat.pair N k, fun n => ?_⟩
      rw [Nat.unpair_pair, key]
      by_cases hn : n ≤ N
      · exact Or.inl hn
      · right
        have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have := hN n (by omega)
        rw [rate, le_div_iff₀ hpos] at this
        nlinarith
    · rintro ⟨i, h⟩
      refine ⟨1 / (i.unpair.2 + 1), by positivity, ?_⟩
      filter_upwards [eventually_gt_atTop i.unpair.1] with n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [rate, le_div_iff₀ hpos, mul_comm]
      exact ((key _ _ n).1 (h n)).resolve_left (by omega)

#print axioms Describability.Bell.rate_effLimitVerifiable

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- If the rounds are won (lost) from N on, the rate tends to 1 (to 0). -/
theorem rate_tail (w : T → Bool) (y : ℕ → T) (N n : ℕ) (hn : 0 < n) :
    ((∀ i ≥ N, w (y i) = true) → 1 - (N : ℝ) / n ≤ rate w y n) ∧
    ((∀ i ≥ N, w (y i) = false) → rate w y n ≤ (N : ℝ) / n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ v : T → Bool, (∀ i ≥ N, v (y i) = false) → hits (fun _ t => v t) y n ≤ N := by
    intro v hv
    calc hits (fun _ t => v t) y n
        ≤ ∑ i ∈ Finset.range n, if i < N then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : i < N
          · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
          · simp [h, hv i (not_lt.1 h)]
      _ ≤ N := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have : (Finset.range n).filter (· < N) ⊆ Finset.range N := fun i hi => by
            simp only [Finset.mem_filter] at hi; exact Finset.mem_range.2 hi.2
          exact_mod_cast (Finset.card_le_card this).trans_eq (Finset.card_range N)
  constructor
  · intro h
    have h1 := key (fun t => !w t) fun i hi => by simp [h i hi]
    rw [hits_not (fun _ t => w t)] at h1
    rw [rate, le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  · intro h
    exact div_le_div_of_nonneg_right (key w h) hpos.le

#print axioms Describability.Bell.rate_tail

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem limits_of_tail (w : T → Bool) (y : ℕ → T) (N : ℕ) :
    ((∀ i ≥ N, w (y i) = true) → liminf (rate w y) atTop = 1) ∧
    ((∀ i ≥ N, w (y i) = false) → limsup (rate w y) atTop = 0) := by
  have h0 : Tendsto (fun n : ℕ => (N : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  constructor
  · intro h
    refine Tendsto.liminf_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => 1 - (N : ℝ) / n) (h := fun _ => 1) (by simpa using h0.const_sub 1)
      tendsto_const_nhds ?_ (Eventually.of_forall fun n => (rate_mem _ y n).2))
    filter_upwards [eventually_gt_atTop 0] with n hn using (rate_tail w y N n hn).1 h
  · intro h
    refine Tendsto.limsup_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => 0) (h := fun n : ℕ => (N : ℝ) / n) tendsto_const_nhds h0
      (Eventually.of_forall fun n => (rate_mem _ y n).1) ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn using (rate_tail w y N n hn).2 h

#print axioms Describability.Bell.limits_of_tail

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
/-- A set of yes/no sequences that contains a countable intersection of dense open sets, but no whole
cylinder, is not verifiable in the limit (Baire's theorem). -/
theorem not_limitVerifiable_of_generic {A : Set (ℕ → Bool)} {U : ℕ → Set (ℕ → Bool)}
    (hUo : ∀ k, IsOpen (U k)) (hUd : ∀ k, Dense (U k)) (hUA : ⋂ k, U k ⊆ A)
    (hout : ∀ (x : ℕ → Bool) (N : ℕ), ∃ y, y ∉ A ∧ ∀ i < N, y i = x i) :
    ¬ LimitVerifiableN A := by
  rintro ⟨M, hM⟩
  let F : ℕ → Set (ℕ → Bool) := fun N => ⋃ n ≥ N, {z | M (prefN z n) = false}
  have hFo : ∀ N, IsOpen (F N) := fun N =>
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_prefN n fun l => M l = false
  have hFd : ∀ N, Dense (F N) := fun N => dense_of_extend fun x N' => by
    obtain ⟨y, hyA, hy⟩ := hout x N'
    have := mt (hM y).2 hyA
    push Not at this
    obtain ⟨n, hn, h⟩ := this N
    exact ⟨y, mem_iUnion₂.2 ⟨n, hn, by simpa using h⟩, hy⟩
  obtain ⟨z, hz⟩ := (dense_iInter_of_isOpen (f := fun i : ℕ ⊕ ℕ => Sum.elim F U i)
    (by rintro (i | i); exacts [hFo i, hUo i])
    (by rintro (i | i); exacts [hFd i, hUd i])).nonempty
  rw [mem_iInter] at hz
  obtain ⟨s, hs⟩ := (hM z).1 (hUA (mem_iInter.2 fun k => hz (Sum.inr k)))
  obtain ⟨n, hn, h⟩ := mem_iUnion₂.1 (hz (Sum.inl s))
  rw [mem_ofPred_eq, hs n hn] at h
  exact Bool.noConfusion h

#print axioms Describability.Bell.not_limitVerifiable_of_generic

/-- The transcript that wins in the round i exactly if b i. -/
def spread (t₁ t₀ : T) (b : ℕ → Bool) (i : ℕ) : T := bif b i then t₁ else t₀

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem rate_spread {w : T → Bool} {t₁ t₀ : T} (h₁ : w t₁ = true) (h₀ : w t₀ = false)
    (b : ℕ → Bool) : rate w (spread t₁ t₀ b) = rate (fun x => x) b := by
  funext n
  simp only [rate, hits, spread]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rcases Bool.eq_false_or_eq_true (b i) with h | h <;> simp [h, h₁, h₀]

#print axioms Describability.Bell.rate_spread

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem limit_spread {H : Set (ℕ → T)} (t₁ t₀ : T) (h : LimitVerifiableN H) :
    LimitVerifiableN {b : ℕ → Bool | spread t₁ t₀ b ∈ H} := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun l => M (l.map fun x => bif x then t₁ else t₀), fun b => ?_⟩
  have : ∀ n, (prefN b n).map (fun x => bif x then t₁ else t₀) = prefN (spread t₁ t₀ b) n := by
    intro n; simp [prefN, spread, List.map_ofFn, Function.comp_def]
  simp only [mem_ofPred_eq, hM, this]

#print axioms Describability.Bell.limit_spread

-- Auxiliary lemma for the statistical Bell-type model; no separate counterpart in the paper (formalization tool).
theorem exists_large {N k : ℕ} : ∃ n : ℕ, k ≤ n ∧ 0 < n ∧ (N : ℝ) / n ≤ 1 / (k + 1) := by
  refine ⟨(N + 1) * (k + 1), by nlinarith, by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]

#print axioms Describability.Bell.exists_large

/-- In the paper: Section 4.7, statistical certification, what the judge can observe: "the lower
limit of the rate exceeds c" is not refutable in the limit, by no judge (0 ≤ c < 1; both outcomes
of a round are possible). -/
theorem rate_not_limitRefutable {w : T → Bool} {t₁ t₀ : T} (h₁ : w t₁ = true)
    (h₀ : w t₀ = false) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ LimitVerifiableN {y : ℕ → T | c < liminf (rate w y) atTop}ᶜ := by
  intro h
  have h := limit_spread t₁ t₀ h
  simp only [mem_compl_iff, mem_ofPred_eq, rate_spread h₁ h₀] at h
  refine not_limitVerifiable_of_generic
    (U := fun k => ⋃ n ≥ k, {b | 0 < n ∧ hits (fun _ x => x) b n / n ≤ 1 / ((k : ℝ) + 1)})
    (fun k => isOpen_iUnion fun n => isOpen_iUnion fun _ => ?_)
    (fun k => dense_of_extend fun x N => ?_) ?_ (fun x N => ?_) h
  · simp only [hits_eq_wins (fun x => x)]
    exact isOpen_prefN n fun l => 0 < n ∧ (wins (fun x => x) l : ℝ) / n ≤ 1 / ((k : ℝ) + 1)
  · obtain ⟨n, hkn, hn, hN⟩ := exists_large (N := N) (k := k)
    let y : ℕ → Bool := fun i => if i < N then x i else false
    refine ⟨y, mem_iUnion₂.2 ⟨n, hkn, hn, ?_⟩, fun i hi => by simp [y, hi]⟩
    exact ((rate_tail (fun x => x) y N n hn).2 fun i hi => by simp [y, not_lt.2 hi]).trans hN
  · intro b hb
    rw [mem_iInter] at hb
    simp only [mem_ofPred_eq, not_lt]
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hev⟩ := (lt_liminf_rate (fun n => (rate_mem _ b n).1)
      (fun n => (rate_mem _ b n).2) c).1 hlt
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn, -, hle⟩ := mem_iUnion₂.1 (hb (max N k))
    have h1 := hN n ((le_max_left _ _).trans hn)
    have h2 : 1 / (((max N k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ (max N k : ℕ) := by exact_mod_cast le_max_right N k
      linarith
    linarith
  · let y : ℕ → Bool := fun i => if i < N then x i else true
    refine ⟨y, ?_, fun i hi => by simp [y, hi]⟩
    simp only [mem_ofPred_eq, not_not]
    rw [(limits_of_tail (fun x => x) y N).1 fun i hi => by simp [y, not_lt.2 hi]]
    exact hc1

#print axioms Describability.Bell.rate_not_limitRefutable

/-- In the paper: Section 4.7, statistical certification, what the judge can observe: with the upper
limit, as in the premise of `certify_stat`, the hypothesis is not even verifiable in the limit. A
judge can observe the stronger premise with the lower limit. -/
theorem rateSup_not_limitVerifiable {w : T → Bool} {t₁ t₀ : T} (h₁ : w t₁ = true)
    (h₀ : w t₀ = false) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ LimitVerifiableN {y : ℕ → T | c < limsup (rate w y) atTop} := by
  intro h
  have h := limit_spread t₁ t₀ h
  simp only [mem_ofPred_eq, rate_spread h₁ h₀] at h
  refine not_limitVerifiable_of_generic
    (U := fun k => ⋃ n ≥ k, {b | 0 < n ∧ 1 - 1 / ((k : ℝ) + 1) ≤ hits (fun _ x => x) b n / n})
    (fun k => isOpen_iUnion fun n => isOpen_iUnion fun _ => ?_)
    (fun k => dense_of_extend fun x N => ?_) ?_ (fun x N => ?_) h
  · simp only [hits_eq_wins (fun x => x)]
    exact isOpen_prefN n fun l => 0 < n ∧ 1 - 1 / ((k : ℝ) + 1) ≤ (wins (fun x => x) l : ℝ) / n
  · obtain ⟨n, hkn, hn, hN⟩ := exists_large (N := N) (k := k)
    let y : ℕ → Bool := fun i => if i < N then x i else true
    refine ⟨y, mem_iUnion₂.2 ⟨n, hkn, hn, ?_⟩, fun i hi => by simp [y, hi]⟩
    have := (rate_tail (fun x => x) y N n hn).1 fun i hi => by simp [y, not_lt.2 hi]
    simp only [rate] at this
    linarith
  · intro b hb
    rw [mem_iInter] at hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (1 - c) / 2 by linarith)
    refine (lt_limsup_rate (fun n => (rate_mem _ b n).1) (fun n => (rate_mem _ b n).2) c).2
      ⟨(1 - c) / 2, by linarith, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨n, hn, -, hle⟩ := mem_iUnion₂.1 (hb (max N k))
    refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
    have h2 : 1 / (((max N k : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k : ℝ) ≤ (max N k : ℕ) := by exact_mod_cast le_max_right N k
      linarith
    linarith
  · let y : ℕ → Bool := fun i => if i < N then x i else false
    refine ⟨y, ?_, fun i hi => by simp [y, hi]⟩
    simp only [mem_ofPred_eq, not_lt]
    rw [(limits_of_tail (fun x => x) y N).2 fun i hi => by simp [y, not_lt.2 hi]]
    exact hc0

#print axioms Describability.Bell.rateSup_not_limitVerifiable

/-- In the paper: Section 4.7, statistical certification, what the judge can observe: "the lower
limit of the rate exceeds c" is neither surely verifiable nor surely refutable: every finite
transcript can be continued both ways. -/
theorem rate_not_surely {w : T → Bool} {t₁ t₀ : T} (h₁ : w t₁ = true) (h₀ : w t₀ = false)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ SurelyVerifiableN {y : ℕ → T | c < liminf (rate w y) atTop} ∧
      ¬ SurelyVerifiableN {y : ℕ → T | c < liminf (rate w y) atTop}ᶜ := by
  let ext : (ℕ → T) → ℕ → T → ℕ → T := fun y n t i => if i < n then y i else t
  have hp : ∀ y n t, prefN (ext y n t) n = prefN y n := fun y n t => by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [prefN, ext]
  have hin : ∀ y n, c < liminf (rate w (ext y n t₁)) atTop := fun y n => by
    rw [(limits_of_tail w _ n).1 fun i hi => by simp [ext, not_lt.2 hi, h₁]]; exact hc1
  have hout : ∀ y n, ¬ c < liminf (rate w (ext y n t₀)) atTop := fun y n hlt => by
    have h2 := (limits_of_tail w (ext y n t₀) n).2 fun i hi => by simp [ext, not_lt.2 hi, h₀]
    have h3 : liminf (rate w (ext y n t₀)) atTop ≤ limsup (rate w (ext y n t₀)) atTop :=
      liminf_le_limsup (isBoundedUnder_of ⟨1, fun n => (rate_mem _ _ n).2⟩)
        (isBoundedUnder_of ⟨0, fun n => (rate_mem _ _ n).1⟩)
    linarith
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := (hM _).1 (hin (fun _ => t₁) 0)
    exact hout _ n ((hM _).2 ⟨n, by rw [hp]; exact hn⟩)
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := (hM _).1 (hout (fun _ => t₁) 0)
    exact (hM (ext _ n t₁)).2 ⟨n, by rw [hp]; exact hn⟩ (hin _ n)

#print axioms Describability.Bell.rate_not_surely

/-- In the paper: Section 4.7, comparison with the noiseless version: "every round is won" is surely
refutable (`wins_refutable`), and hence also effectively verifiable in the limit. So the noiseless
hypothesis is not harder to verify in the limit than the statistical one; the difference is that it
is surely refutable, the statistical one is not. -/
theorem wins_effLimitVerifiable [Primcodable T] [Inhabited T] {w : T → Bool} (hw : Computable w) :
    EffLimitVerifiableN {y : ℕ → T | ∀ n, w (y n) = true} :=
  effLimit_of_effRefutable (wins_refutable hw)

#print axioms Describability.Bell.wins_effLimitVerifiable

/-- "Every round is won" is not surely verifiable. -/
theorem wins_not_surelyVerifiable {w : T → Bool} {t₁ t₀ : T} (h₁ : w t₁ = true)
    (h₀ : w t₀ = false) : ¬ SurelyVerifiableN {y : ℕ → T | ∀ n, w (y n) = true} := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (hM fun _ => t₁).1 fun _ => h₁
  have := (hM fun i => if i < n then t₁ else t₀).2 ⟨n, by
    convert hn using 2
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [prefN]⟩
  have := this n
  simp [h₀] at this

#print axioms Describability.Bell.wins_not_surelyVerifiable

end Observable

end Describability.Bell
