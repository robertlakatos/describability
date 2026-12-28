import Describability.RandomJudge

/-!
# The interactive judge that uses randomness

In the paper: Section 4.5, Theorem 16 for the judge that uses randomness, memoryless respondent.
Both the questioning rule and the verdict may depend on the coin tosses r: a judge is a pair (q, M)
with q^r : transcripts → questions and M^r : transcripts → {yes, no}.

**Results.** (For arbitrary judges: countable answer set, measurable question rule.)
* For every interactive random judge there is a passive random judge that, for every outcome r of
  the coin tosses, settles on "yes" on exactly the same respondents
  (`exists_passive`, `effJudge_sim`), and conversely (`exists_interactive`,
  `exists_interactive_eff`). So the *probability* of settling is the same for every respondent, and
  every notion defined by these probabilities is the same (`intGap_iff`, `intEffGap_iff`,
  `intEffAlmostSure_iff`).
* Hence Theorems 2 and 9 for the interactive random judge (`int_random_notK`, `int_random_thm9`).

The simulation is the slowed-down one of `Interactive.lean`, applied to each r separately. For
effective judges the simulation has to be computable from r, uniformly (`simD_spec`).
-/

namespace Describability.RandomJudge

open MeasureTheory Set Filter Topology
open Describability.CantorSpace Describability.Interactive

section Defs

variable {α : Type*}

/-- The event that the interactive random judge (q, M) settles permanently on "yes" when it
questions the memoryless respondent σ. -/
def IntSettles (q : Cantor → List (ℕ × α) → ℕ) (M : Cantor → List (ℕ × α) → Bool) (σ : ℕ → α) :
    Set Cantor :=
  {r | ∃ s, ∀ t ≥ s, M r (run (q r) σ t) = true}

/-- The questions of the random rule are measurable functions of the coin tosses. -/
def MeasurableRule (q : Cantor → List (ℕ × α) → ℕ) : Prop :=
  ∀ t k, MeasurableSet {r | q r t = k}

/-- For each outcome of the coin tosses the passive simulation settles exactly when the interactive
judge does. -/
theorem settles_sim (q : Cantor → List (ℕ × α) → ℕ) (M : Cantor → List (ℕ × α) → Bool)
    (σ : ℕ → α) : Settles (fun r l => M r (simT (q r) l)) σ = IntSettles q M σ := by
  ext r
  simp only [Settles, IntSettles, mem_ofPred_eq, simT_prefN]
  exact eventually_stage_iff (q r) σ fun n => M r (run (q r) σ n) = true

#print axioms Describability.RandomJudge.settles_sim

-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem simT_rec (q : List (ℕ × α) → ℕ) (l : List α) (n : ℕ) (hn : n + 1 ≤ l.length) :
    simT q (l.take (n + 1)) = stepT q (l.take (n + 1)) (simT q (l.take n)) := by
  have key : ∀ k ≤ n, Nat.rec (motive := fun _ => List (ℕ × α)) []
      (fun i t => stepT q ((l.take (n + 1)).take (i + 1)) t) k =
      Nat.rec (motive := fun _ => List (ℕ × α)) []
        (fun i t => stepT q ((l.take n).take (i + 1)) t) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      simp only at ih' ⊢
      rw [ih', List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)]
  have h1 : (l.take (n + 1)).length = n + 1 := by simp; omega
  have h2 : (l.take n).length = n := by simp; omega
  have := key n le_rfl
  simp only [simT, h1, h2] at this ⊢
  rw [this, List.take_take, min_self]

#print axioms Describability.RandomJudge.simT_rec

-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem measurableSet_simT [Countable α] {q : Cantor → List (ℕ × α) → ℕ} (hq : MeasurableRule q)
    (l : List α) (t : List (ℕ × α)) : MeasurableSet {r | simT (q r) l = t} := by
  have key : ∀ n ≤ l.length, ∀ t, MeasurableSet {r | simT (q r) (l.take n) = t} := by
    intro n
    induction n with
    | zero => intro _ t; by_cases h : ([] : List (ℕ × α)) = t <;> simp [simT, h]
    | succ n ih =>
      intro hn t
      have e : {r | simT (q r) (l.take (n + 1)) = t} = ⋃ t', ⋃ k,
          {r | simT (q r) (l.take n) = t'} ∩ ({r | q r t' = k} ∩
            {_r | ((l.take (n + 1))[k]?).elim t' (fun a => t' ++ [(k, a)]) = t}) := by
        ext r
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, simT_rec _ l n hn, stepT]
        exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨t', k, h1, h2, h3⟩ => by rw [h1, h2]; exact h3⟩
      rw [e]
      exact MeasurableSet.iUnion fun t' => MeasurableSet.iUnion fun k =>
        (ih (by omega) t').inter ((hq t' k).inter (MeasurableSet.const _))
  simpa using key l.length le_rfl t

#print axioms Describability.RandomJudge.measurableSet_simT

/-- In the paper: Theorem 16 for the judge that uses randomness, arbitrary judges, countable
answer set, measurable question rule: for every interactive random judge there is a passive one with, for every respondent σ, exactly the same
event "settles on yes" (hence the same probability). -/
theorem exists_passive [Countable α] {q : Cantor → List (ℕ × α) → ℕ}
    {M : Cantor → List (ℕ × α) → Bool} (hq : MeasurableRule q) (hM : MeasurableJudge M) :
    ∃ M' : Cantor → List α → Bool, MeasurableJudge M' ∧
      ∀ σ, Settles M' σ = IntSettles q M σ := by
  refine ⟨fun r l => M r (simT (q r) l), fun l => ?_, settles_sim q M⟩
  have : {r | M r (simT (q r) l) = true} =
      ⋃ t, {r | simT (q r) l = t} ∩ {r | M r t = true} := by
    ext r
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨t, h1, h2⟩ => by rwa [h1]⟩
  rw [this]
  exact MeasurableSet.iUnion fun t => (measurableSet_simT hq l t).inter (hM t)

#print axioms Describability.RandomJudge.exists_passive

/-- In the paper: Theorem 16 for the judge that uses randomness, converse direction: a passive random
judge is an interactive one that asks 0, 1, 2, … in turn. -/
theorem exists_interactive {M : Cantor → List α → Bool} (hM : MeasurableJudge M) :
    ∃ (q : Cantor → List (ℕ × α) → ℕ) (M' : Cantor → List (ℕ × α) → Bool), MeasurableRule q ∧
      MeasurableJudge M' ∧ ∀ σ, IntSettles q M' σ = Settles M σ := by
  refine ⟨fun _ => List.length, fun r t => M r (t.map Prod.snd), fun t k => MeasurableSet.const _,
    fun t => hM _, fun σ => ?_⟩
  simp only [IntSettles, Settles, (run_length σ _).2]

#print axioms Describability.RandomJudge.exists_interactive

end Defs

/-! ## Effective judges -/

section Effective

variable {α : Type*} [Primcodable α]

/-- The random word w shows that k is the question after the transcript t. -/
def shows (D : List (ℕ × α) → ℕ → List Bool → Bool) (w : List Bool) (t : List (ℕ × α)) (k : ℕ) :
    Bool :=
  (List.range (w.length + 1)).any fun j => D t k (w.take j)

/-- The random word w determines the question after the transcript t. -/
def askOk (D : List (ℕ × α) → ℕ → List Bool → Bool) (w : List Bool) (t : List (ℕ × α)) : Bool :=
  (List.range (w.length + 1)).any (shows D w t)

/-- The question read from the random word w: the number of k ≤ |w| such that no number up to k is
shown to be the question. -/
def ask (D : List (ℕ × α) → ℕ → List Bool → Bool) (w : List Bool) (t : List (ℕ × α)) : ℕ :=
  (List.range (w.length + 1)).countP fun k => !(List.range (k + 1)).any (shows D w t)

/-- The decision table of the simulating passive judge: the random word w determines every question
of the simulation, and then the verdict b. -/
def simD (Dq : List (ℕ × α) → ℕ → List Bool → Bool) (Dm : List (ℕ × α) → Bool → List Bool → Bool)
    (l : List α) (b : Bool) (w : List Bool) : Bool :=
  ((List.range (l.length + 1)).all fun i => askOk Dq w (simT (ask Dq w) (l.take i))) &&
    (List.range (w.length + 1)).any fun j => Dm (simT (ask Dq w) l) b (w.take j)

-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem countP_range_lt (k n : ℕ) :
    (List.range n).countP (fun i => decide (i < k)) = min k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < k <;> simp [h] <;> omega

#print axioms Describability.RandomJudge.countP_range_lt

omit [Primcodable α] in
-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem shows_iff {D : List (ℕ × α) → ℕ → List Bool → Bool} (r : Cantor) (L : ℕ)
    (t : List (ℕ × α)) (k : ℕ) :
    shows D (pref r L) t k = true ↔ ∃ j ≤ L, D t k (pref r j) = true := by
  simp only [shows, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, length_pref]
  exact exists_congr fun j => and_congr_right fun hj => by rw [take_pref r hj]

#print axioms Describability.RandomJudge.shows_iff

omit [Primcodable α] in
-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
/-- A determined question is the right one. -/
theorem ask_eq {D : List (ℕ × α) → ℕ → List Bool → Bool} {q : Cantor → List (ℕ × α) → ℕ}
    (hD : ∀ r t k, q r t = k ↔ ∃ L, D t k (pref r L) = true) {r : Cantor} {L : ℕ}
    {t : List (ℕ × α)} (h : askOk D (pref r L) t = true) : ask D (pref r L) t = q r t := by
  simp only [askOk, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, length_pref] at h
  obtain ⟨k, hkL, hk⟩ := h
  have hun : ∀ k', shows D (pref r L) t k' = true → k' = q r t := fun k' h' => by
    obtain ⟨j, -, hj⟩ := (shows_iff r L t k').1 h'
    exact ((hD r t k').2 ⟨j, hj⟩).symm
  obtain rfl := hun k hk
  have e : (fun k => !(List.range (k + 1)).any (shows D (pref r L) t)) =
      fun k => decide (k < q r t) := by
    funext k
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Nat.lt_succ_iff,
      decide_eq_true_eq]
    constructor
    · intro h'
      by_contra hlt
      exact h' _ (not_lt.1 hlt) hk
    · intro h' j hj hs
      have := hun j hs
      omega
  rw [ask, e, countP_range_lt, length_pref]
  omega

#print axioms Describability.RandomJudge.ask_eq

omit [Primcodable α] in
-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem askOk_eventually {D : List (ℕ × α) → ℕ → List Bool → Bool}
    {q : Cantor → List (ℕ × α) → ℕ}
    (hD : ∀ r t k, q r t = k ↔ ∃ L, D t k (pref r L) = true) (r : Cantor) (t : List (ℕ × α)) :
    ∃ L₀, ∀ L ≥ L₀, askOk D (pref r L) t = true := by
  obtain ⟨j, hj⟩ := (hD r t _).1 rfl
  refine ⟨max j (q r t), fun L hL => ?_⟩
  simp only [askOk, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, length_pref]
  exact ⟨q r t, by omega, (shows_iff r L t _).2 ⟨j, by omega, hj⟩⟩

#print axioms Describability.RandomJudge.askOk_eventually

omit [Primcodable α] in
-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
/-- If all questions are determined, the simulation from the word is the real simulation. -/
theorem simT_ask {D : List (ℕ × α) → ℕ → List Bool → Bool} {q : Cantor → List (ℕ × α) → ℕ}
    (hD : ∀ r t k, q r t = k ↔ ∃ L, D t k (pref r L) = true) {r : Cantor} {L : ℕ} (l : List α) :
    ∀ n ≤ l.length, (∀ i < n, askOk D (pref r L) (simT (q r) (l.take i)) = true ∨
      askOk D (pref r L) (simT (ask D (pref r L)) (l.take i)) = true) →
      simT (ask D (pref r L)) (l.take n) = simT (q r) (l.take n) := by
  intro n
  induction n with
  | zero => intro _ _; simp [simT]
  | succ n ih =>
    intro hn h
    have ih' := ih (by omega) fun i hi => h i (by omega)
    have hok : askOk D (pref r L) (simT (q r) (l.take n)) = true := by
      rcases h n (Nat.lt_succ_self n) with h | h
      · exact h
      · rwa [ih'] at h
    rw [simT_rec _ l n hn, simT_rec _ l n hn, ih', stepT, stepT, ask_eq hD hok]

#print axioms Describability.RandomJudge.simT_ask

omit [Primcodable α] in
-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem simD_spec {Dq : List (ℕ × α) → ℕ → List Bool → Bool}
    {Dm : List (ℕ × α) → Bool → List Bool → Bool} {q : Cantor → List (ℕ × α) → ℕ}
    {M : Cantor → List (ℕ × α) → Bool}
    (hq : ∀ r t k, q r t = k ↔ ∃ L, Dq t k (pref r L) = true)
    (hM : ∀ r t b, M r t = b ↔ ∃ L, Dm t b (pref r L) = true) (r : Cantor) (l : List α)
    (b : Bool) : M r (simT (q r) l) = b ↔ ∃ L, simD Dq Dm l b (pref r L) = true := by
  simp only [simD, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff, length_pref]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (hM r _ b).1 h
    choose L₀ hL₀ using fun i => askOk_eventually hq r (simT (q r) (l.take i))
    let L := max j ((Finset.range (l.length + 1)).sup L₀)
    have hok : ∀ i ≤ l.length, askOk Dq (pref r L) (simT (q r) (l.take i)) = true := by
      intro i hi
      refine hL₀ i L (le_trans ?_ (le_max_right _ _))
      exact Finset.le_sup (f := L₀) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have hsim : ∀ n ≤ l.length, simT (ask Dq (pref r L)) (l.take n) = simT (q r) (l.take n) :=
      fun n hn => simT_ask hq l n hn fun i hi => Or.inl (hok i (by omega))
    refine ⟨L, fun i hi => by rw [hsim i hi]; exact hok i hi, j, le_max_left _ _, ?_⟩
    have := hsim l.length le_rfl
    rw [List.take_length] at this
    rw [this, take_pref r (le_max_left _ _)]
    exact hj
  · rintro ⟨L, h1, j, hj, h2⟩
    have := simT_ask hq (r := r) (L := L) l l.length le_rfl fun i hi => Or.inr (h1 i (by omega))
    rw [List.take_length] at this
    rw [this, take_pref r hj] at h2
    exact (hM r _ b).2 ⟨j, h2⟩

#print axioms Describability.RandomJudge.simD_spec

-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem computable_shows {D : List (ℕ × α) → ℕ → List Bool → Bool}
    (hD : Computable fun p : List (ℕ × α) × ℕ × List Bool => D p.1 p.2.1 p.2.2) :
    Computable₂ fun (p : List Bool × List (ℕ × α)) (k : ℕ) => shows D p.1 p.2 k := by
  have e : Computable fun p : ((List Bool × List (ℕ × α)) × ℕ) × ℕ =>
      ((p.1.1.2, p.1.2, p.1.1.1.take p.2) : List (ℕ × α) × ℕ × List Bool) :=
    (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
      (Primrec.snd.comp Primrec.fst) (Primrec.list_take.comp Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).to_comp
  have h : Computable₂ fun (p : (List Bool × List (ℕ × α)) × ℕ) (j : ℕ) =>
      D p.1.2 p.2 (p.1.1.take j) := (hD.comp e).of_eq fun _ => rfl
  exact computable_list_any
    (f := fun p : (List Bool × List (ℕ × α)) × ℕ => List.range (p.1.1.length + 1))
    (p := fun p j => D p.1.2 p.2 (p.1.1.take j))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      (Primrec.fst.comp Primrec.fst)))).to_comp h

#print axioms Describability.RandomJudge.computable_shows

-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem computable_askOk {D : List (ℕ × α) → ℕ → List Bool → Bool}
    (hD : Computable fun p : List (ℕ × α) × ℕ × List Bool => D p.1 p.2.1 p.2.2) :
    Computable fun p : List Bool × List (ℕ × α) => askOk D p.1 p.2 :=
  computable_list_any (f := fun p : List Bool × List (ℕ × α) => List.range (p.1.length + 1))
    (p := fun p k => shows D p.1 p.2 k)
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      Primrec.fst))).to_comp (computable_shows hD)

#print axioms Describability.RandomJudge.computable_askOk

-- Auxiliary lemma for the interactive random judge; no separate counterpart in the paper (formalization tool).
theorem computable_ask {D : List (ℕ × α) → ℕ → List Bool → Bool}
    (hD : Computable fun p : List (ℕ × α) × ℕ × List Bool => D p.1 p.2.1 p.2.2) :
    Computable₂ fun (w : List Bool) (t : List (ℕ × α)) => ask D w t := by
  have hnot : Computable (fun b : Bool => !b) := (Primrec.dom_bool _).to_comp
  have e : Computable fun p : ((List Bool × List (ℕ × α)) × ℕ) × ℕ => (p.1.1, p.2) :=
    Computable.pair (Computable.fst.comp Computable.fst) Computable.snd
  have h1 : Computable₂ fun (p : (List Bool × List (ℕ × α)) × ℕ) (j : ℕ) =>
      shows D p.1.1 p.1.2 j := ((computable_shows hD).comp (Computable.fst.comp e)
        (Computable.snd.comp e)).of_eq fun _ => rfl
  have h2 : Computable fun p : (List Bool × List (ℕ × α)) × ℕ =>
      (List.range (p.2 + 1)).any (shows D p.1.1 p.1.2) :=
    computable_list_any (f := fun p : (List Bool × List (ℕ × α)) × ℕ => List.range (p.2 + 1))
      (p := fun p j => shows D p.1.1 p.1.2 j)
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)).to_comp h1
  have h3 : Computable₂ fun (p : List Bool × List (ℕ × α)) (k : ℕ) =>
      !(List.range (k + 1)).any (shows D p.1 p.2) := (hnot.comp h2).of_eq fun _ => rfl
  exact computable_list_countP
    (f := fun p : List Bool × List (ℕ × α) => List.range (p.1.length + 1))
    (p := fun p k => !(List.range (k + 1)).any (shows D p.1 p.2))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
      Primrec.fst))).to_comp h3

#print axioms Describability.RandomJudge.computable_ask

/-- In the paper: Theorem 16 for the judge that uses randomness, effective form, the simulation: if
q^r and M^r are computable from r uniformly, so is the simulating passive judge. -/
theorem effJudge_sim {q : Cantor → List (ℕ × α) → ℕ} {M : Cantor → List (ℕ × α) → Bool}
    (hq : UnifComputable q) (hM : UnifComputable M) : EffJudge fun r l => M r (simT (q r) l) := by
  obtain ⟨Dq, hDq, hq⟩ := hq
  obtain ⟨Dm, hDm, hM⟩ := hM
  refine ⟨simD Dq Dm, ?_, fun r l b => simD_spec hq hM r l b⟩
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hsim : Computable₂ fun (w : List Bool) (l : List α) => simT (ask Dq w) l :=
    computable_simT (computable_ask hDq)
  have e1 : Computable fun p : (List α × Bool × List Bool) × ℕ =>
      (p.1.2.2, simT (ask Dq p.1.2.2) (p.1.1.take p.2)) := by
    have hw : Primrec fun p : (List α × Bool × List Bool) × ℕ => p.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hl : Primrec fun p : (List α × Bool × List Bool) × ℕ => p.1.1.take p.2 :=
      Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
    exact Computable.pair hw.to_comp (hsim.comp hw.to_comp hl.to_comp)
  have h1 : Computable₂ fun (p : List α × Bool × List Bool) (i : ℕ) =>
      askOk Dq p.2.2 (simT (ask Dq p.2.2) (p.1.take i)) :=
    ((computable_askOk hDq).comp e1).of_eq fun _ => rfl
  have h2 : Computable fun p : List α × Bool × List Bool => (List.range (p.1.length + 1)).all
      fun i => askOk Dq p.2.2 (simT (ask Dq p.2.2) (p.1.take i)) :=
    computable_list_all (f := fun p : List α × Bool × List Bool => List.range (p.1.length + 1))
      (p := fun p i => askOk Dq p.2.2 (simT (ask Dq p.2.2) (p.1.take i)))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
        Primrec.fst))).to_comp h1
  have e2 : Computable fun p : (List α × Bool × List Bool) × ℕ =>
      ((simT (ask Dq p.1.2.2) p.1.1, p.1.2.1, p.1.2.2.take p.2) :
        List (ℕ × α) × Bool × List Bool) := by
    have hw : Primrec fun p : (List α × Bool × List Bool) × ℕ => p.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hl : Primrec fun p : (List α × Bool × List Bool) × ℕ => p.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hb : Primrec fun p : (List α × Bool × List Bool) × ℕ => p.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    exact Computable.pair (hsim.comp hw.to_comp hl.to_comp)
      (Computable.pair hb.to_comp (Primrec.list_take.comp Primrec.snd hw).to_comp)
  have h3 : Computable₂ fun (p : List α × Bool × List Bool) (j : ℕ) =>
      Dm (simT (ask Dq p.2.2) p.1) p.2.1 (p.2.2.take j) := (hDm.comp e2).of_eq fun _ => rfl
  have h4 : Computable fun p : List α × Bool × List Bool => (List.range (p.2.2.length + 1)).any
      fun j => Dm (simT (ask Dq p.2.2) p.1) p.2.1 (p.2.2.take j) :=
    computable_list_any (f := fun p : List α × Bool × List Bool => List.range (p.2.2.length + 1))
      (p := fun p j => Dm (simT (ask Dq p.2.2) p.1) p.2.1 (p.2.2.take j))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp
        (Primrec.snd.comp Primrec.snd)))).to_comp h3
  exact (hand.comp h2 h4).of_eq fun _ => rfl

#print axioms Describability.RandomJudge.effJudge_sim

/-- In the paper: Theorem 16 for the judge that uses randomness, effective form: a passive effective
random judge is an interactive one that asks 0, 1, 2, … in turn. -/
theorem exists_interactive_eff {M : Cantor → List α → Bool} (hM : EffJudge M) :
    ∃ (q : Cantor → List (ℕ × α) → ℕ) (M' : Cantor → List (ℕ × α) → Bool), UnifComputable q ∧
      UnifComputable M' ∧ ∀ σ, IntSettles q M' σ = Settles M σ := by
  obtain ⟨D, hDc, hD⟩ := hM
  refine ⟨fun _ => List.length, fun r t => M r (t.map Prod.snd), ?_, ?_, fun σ => ?_⟩
  · refine ⟨fun t k _ => decide (t.length = k), ?_, fun r t k => by simp⟩
    exact (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).to_comp
  · exact ⟨fun t b w => D (t.map Prod.snd) b w, (hDc.comp (Computable.pair
      (computable_map_snd.comp Computable.fst) Computable.snd)).of_eq fun _ => rfl,
      fun r t b => hD r _ b⟩
  · simp only [IntSettles, Settles, (run_length σ _).2]

#print axioms Describability.RandomJudge.exists_interactive_eff

end Effective

/-! ## The notions coincide -/

section Notions

variable {α : Type*}

/-- Verification in the limit with a probability gap by an interactive random judge. -/
def IntGapVerifiable (a b : ℝ) (H : Set (ℕ → α)) : Prop :=
  ∃ (q : Cantor → List (ℕ × α) → ℕ) (M : Cantor → List (ℕ × α) → Bool), MeasurableRule q ∧
    MeasurableJudge M ∧ ∀ σ, (σ ∈ H → b ≤ (coin half).real (IntSettles q M σ)) ∧
      (σ ∉ H → (coin half).real (IntSettles q M σ) ≤ a)

/-- The effective version of `IntGapVerifiable`: rule and verdict are computed from the transcript
and the coin tosses. -/
def IntEffGapVerifiable [Primcodable α] (a b : ℝ) (H : Set (ℕ → α)) : Prop :=
  ∃ (q : Cantor → List (ℕ × α) → ℕ) (M : Cantor → List (ℕ × α) → Bool), UnifComputable q ∧
    UnifComputable M ∧ ∀ σ, (σ ∈ H → b ≤ (coin half).real (IntSettles q M σ)) ∧
      (σ ∉ H → (coin half).real (IntSettles q M σ) ≤ a)

/-- Verification with probability 1 by an effective interactive random judge. -/
def IntEffAlmostSureVerifiable [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ (q : Cantor → List (ℕ × α) → ℕ) (M : Cantor → List (ℕ × α) → Bool), UnifComputable q ∧
    UnifComputable M ∧ ∀ σ, σ ∈ H ↔ (coin half).real (IntSettles q M σ) = 1

/-- In the paper: Theorem 16 for the judge that uses randomness: interactive = passive, arbitrary
judges, for all a and b (also without a gap). -/
theorem intGap_iff [Countable α] (a b : ℝ) (H : Set (ℕ → α)) :
    IntGapVerifiable a b H ↔ GapVerifiable a b H := by
  constructor
  · rintro ⟨q, M, hq, hM, h⟩
    obtain ⟨M', hM', e⟩ := exists_passive hq hM
    exact ⟨M', hM', fun σ => by rw [e]; exact h σ⟩
  · rintro ⟨M, hM, h⟩
    obtain ⟨q, M', hq, hM', e⟩ := exists_interactive hM
    exact ⟨q, M', hq, hM', fun σ => by rw [e]; exact h σ⟩

#print axioms Describability.RandomJudge.intGap_iff

/-- In the paper: Theorem 16 for the judge that uses randomness: interactive = passive, computable
judges, for all a and b. -/
theorem intEffGap_iff [Primcodable α] (a b : ℝ) (H : Set (ℕ → α)) :
    IntEffGapVerifiable a b H ↔ EffGapVerifiable a b H := by
  constructor
  · rintro ⟨q, M, hq, hM, h⟩
    exact ⟨_, effJudge_sim hq hM, fun σ => by rw [settles_sim]; exact h σ⟩
  · rintro ⟨M, hM, h⟩
    obtain ⟨q, M', hq, hM', e⟩ := exists_interactive_eff hM
    exact ⟨q, M', hq, hM', fun σ => by rw [e]; exact h σ⟩

#print axioms Describability.RandomJudge.intEffGap_iff

/-- In the paper: Theorem 16 for the judge that uses randomness, verification with
probability 1. -/
theorem intEffAlmostSure_iff [Primcodable α] (H : Set (ℕ → α)) :
    IntEffAlmostSureVerifiable H ↔ EffAlmostSureVerifiable H := by
  constructor
  · rintro ⟨q, M, hq, hM, h⟩
    exact ⟨_, effJudge_sim hq hM, fun σ => by rw [settles_sim]; exact h σ⟩
  · rintro ⟨M, hM, h⟩
    obtain ⟨q, M', hq, hM', e⟩ := exists_interactive_eff hM
    exact ⟨q, M', hq, hM', fun σ => by rw [e]; exact h σ⟩

#print axioms Describability.RandomJudge.intEffAlmostSure_iff

/-- In the paper: Theorem 2 for the interactive judge that uses randomness: with adaptive questions
and coin tosses, two-sided p-verification of "the respondent is not a machine" is possible exactly
for p ≤ 1/2, for arbitrary judges. -/
theorem int_random_notK {p : ℝ} :
    IntGapVerifiable (1 - p) p (Kᶜ : Set Cantor) ↔ p ≤ 1 / 2 :=
  (intGap_iff _ _ _).trans twoSided_notK_iff

#print axioms Describability.RandomJudge.int_random_notK

/-- In the paper: Theorem 9 for the interactive judge that uses randomness. -/
theorem int_random_thm9 {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) {H : Set Cantor}
    (hH : IntEffGapVerifiable (1 - p) p H) (hne : H.Nonempty) (hK : ExcludesMachines H) :
    Cardinal.mk H = Cardinal.continuum :=
  random_thm9 hp hp1 ((intEffGap_iff _ _ _).1 hH) hne hK

#print axioms Describability.RandomJudge.int_random_thm9

end Notions

end Describability.RandomJudge
