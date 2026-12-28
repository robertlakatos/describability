import Describability.Thm14Converse
import Describability.Background

/-!
# Interactive observation (the paper's first further direction)

In the paper: Section 5.3, first further direction: in the actual Turing test the judge asks
questions and adapts the next question to the answers received so far. The rest of the
formalization works with a passive observer who sees `ω↾n`.

**Model.** Questions are natural numbers, answers are elements of α (`Bool` in the Cantor space
theorems). A judge is a pair (q, M): the *questioning rule* `q` maps the transcript so far (the
list of question–answer pairs) to the next question, and the *verdict* `M` maps the transcript to
yes/no. In the effective versions both are computable.

* *Memoryless respondent:* `σ : ℕ → α`; the transcript after n questions is `run q σ n`.
* *Respondent with memory:* `σ : List ℕ → α`; the answer depends on the sequence of all questions
  asked so far, the current one included. The transcript is `runM q σ n`.

**Results.**
1. Memoryless respondents: interactive and passive testability coincide, for sure verification,
   sure refutation and verification in the limit, for arbitrary and for computable judges
   (`int…_iff`). Hence Theorems 1, 2, 9 and 14 and Corollary 10 hold verbatim for the
   interactive judge (`int_thm1a` … `int_thm14_iff`).
2. Respondents with memory: the judge sees one branch of σ only. What a judge with rule q can
   test is exactly what can be tested passively about the *answer sequence* along that branch
   (`memory_…_iff`). "σ is computable" (as a whole) and "the answers along the branch are
   computable" are different hypotheses: every transcript is also produced by a non-computable
   σ (`memory_invisible`). For yes/no answers Theorems 1(a), 2 and 9 hold (`memory_thm1a`, `memory_thm2`,
   `memory_thm9_limit`), the first two even for a rule q known to the demon.

**The simulation.** The passive observer sees σ(0), σ(1), … one by one and follows the
interactive judge, but advances *at most one question per observed answer* (`simT`). So the
simulated stage grows by 0 or 1, and it is unbounded, because every question is eventually
covered. Hence no stage is skipped, which is what the limit verdict needs.
-/

namespace Describability.Interactive

open Set
open Describability.CantorSpace

/-! ## Passive notions over an arbitrary alphabet -/

section Notions

variable {α : Type*}

/-- Surely verifiable by an arbitrary method (Section 2.4), over an arbitrary alphabet. -/
def SurelyVerifiableN (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, ∀ y, y ∈ H ↔ ∃ n, M (prefN y n) = true

/-- Verifiable in the limit by an arbitrary method, over an arbitrary alphabet. -/
def LimitVerifiableN (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, ∀ y, y ∈ H ↔ ∃ s, ∀ t ≥ s, M (prefN y t) = true

/-- Effectively surely verifiable, over an arbitrary alphabet. -/
def EffSurelyVerifiableN [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, Computable M ∧ ∀ y, y ∈ H ↔ ∃ n, M (prefN y n) = true

/-! ## The interactive judge and a memoryless respondent -/

/-- The transcript after n questions: the rule `q` sees the transcript so far and names the next
question; the memoryless respondent σ answers it. -/
def run (q : List (ℕ × α) → ℕ) (σ : ℕ → α) : ℕ → List (ℕ × α)
  | 0 => []
  | n + 1 => run q σ n ++ [(q (run q σ n), σ (q (run q σ n)))]

/-- Interactively surely verifiable: some judge (q, M) says "yes" at some point exactly on H.
Surely refutable means that the complement has this property. -/
def IntSurelyVerifiable (H : Set (ℕ → α)) : Prop :=
  ∃ (q : List (ℕ × α) → ℕ) (M : List (ℕ × α) → Bool), ∀ σ, σ ∈ H ↔ ∃ n, M (run q σ n) = true

/-- Interactively verifiable in the limit: some judge (q, M) says "yes" from some time on forever
exactly on H. -/
def IntLimitVerifiable (H : Set (ℕ → α)) : Prop :=
  ∃ (q : List (ℕ × α) → ℕ) (M : List (ℕ × α) → Bool),
    ∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (run q σ t) = true

/-- The effective version of `IntSurelyVerifiable`: the rule and the verdict are computable. -/
def IntEffSurelyVerifiable [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ (q : List (ℕ × α) → ℕ) (M : List (ℕ × α) → Bool), Computable q ∧ Computable M ∧
    ∀ σ, σ ∈ H ↔ ∃ n, M (run q σ n) = true

/-- The effective version of `IntLimitVerifiable`. -/
def IntEffLimitVerifiable [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ (q : List (ℕ × α) → ℕ) (M : List (ℕ × α) → Bool), Computable q ∧ Computable M ∧
    ∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (run q σ t) = true

end Notions

/-! ## The slowed-down simulation -/

section Simulation

variable {α : Type*}

/-- One step of the simulation: if the answer to the next question is already visible in `l`, the
transcript grows by one entry, otherwise it stays. -/
def stepT (q : List (ℕ × α) → ℕ) (l : List α) (t : List (ℕ × α)) : List (ℕ × α) :=
  (l[q t]?).elim t fun a => t ++ [(q t, a)]

/-- The transcript simulated from the passive observation `l`: one step per observed answer. -/
def simT (q : List (ℕ × α) → ℕ) (l : List α) : List (ℕ × α) :=
  Nat.rec [] (fun n t => stepT q (l.take (n + 1)) t) l.length

/-- The number of questions the simulation has reached after L observed answers. -/
def stage (q : List (ℕ × α) → ℕ) (σ : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | L + 1 => if q (run q σ (stage q σ L)) < L + 1 then stage q σ L + 1 else stage q σ L

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
theorem getElem?_prefN (y : ℕ → α) (L i : ℕ) :
    (prefN y L)[i]? = if i < L then some (y i) else none := by
  by_cases h : i < L <;> simp [prefN, h]

#print axioms Describability.Interactive.getElem?_prefN

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
/-- The simulated transcript is a real transcript, at the stage given by `stage`. -/
theorem simT_prefN (q : List (ℕ × α) → ℕ) (σ : ℕ → α) (L : ℕ) :
    simT q (prefN σ L) = run q σ (stage q σ L) := by
  have key : ∀ n ≤ L, Nat.rec (motive := fun _ => List (ℕ × α)) []
      (fun n t => stepT q ((prefN σ L).take (n + 1)) t) n = run q σ (stage q σ n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      simp only at ih' ⊢
      rw [ih', take_prefN σ hn, stepT, getElem?_prefN, stage]
      by_cases h : q (run q σ (stage q σ n)) < n + 1 <;> simp [h, run]
  have := key L le_rfl
  rw [simT, length_prefN]
  exact this

#print axioms Describability.Interactive.simT_prefN

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
theorem stage_mono (q : List (ℕ × α) → ℕ) (σ : ℕ → α) : Monotone (stage q σ) := by
  refine monotone_nat_of_le_succ fun L => ?_
  rw [stage]
  split_ifs <;> omega

#print axioms Describability.Interactive.stage_mono

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
/-- Every question is covered at some time, so the stage is unbounded. -/
theorem stage_unbounded (q : List (ℕ × α) → ℕ) (σ : ℕ → α) (N : ℕ) : ∃ L, N ≤ stage q σ L := by
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨L, hL⟩ := ih
    let L' := max L (q (run q σ (stage q σ L)))
    have h1 : stage q σ L ≤ stage q σ L' := stage_mono q σ (le_max_left _ _)
    rcases h1.lt_or_eq with h | h
    · exact ⟨L', by omega⟩
    · refine ⟨L' + 1, ?_⟩
      have h2 : q (run q σ (stage q σ L')) < L' + 1 := by
        rw [← h]
        exact Nat.lt_succ_of_le (le_max_right _ _)
      rw [stage]
      simp only [h2, ↓reduceIte]
      omega

#print axioms Describability.Interactive.stage_unbounded

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
/-- No stage is skipped; moreover there is a first time at which it is reached. -/
theorem stage_hits (q : List (ℕ × α) → ℕ) (σ : ℕ → α) (n : ℕ) :
    ∃ L, stage q σ L = n ∧ ∀ L' < L, stage q σ L' < n := by
  classical
  have hex := stage_unbounded q σ n
  refine ⟨Nat.find hex, ?_, fun L' hL' => not_le.1 (Nat.find_min hex hL')⟩
  have h1 := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero => rw [h] at h1; simp only [stage] at h1 ⊢; omega
  | succ L =>
    have h2 : stage q σ L < n := not_le.1 (Nat.find_min hex (by omega))
    rw [h] at h1
    have h3 : stage q σ (L + 1) ≤ stage q σ L + 1 := by
      rw [stage]; split_ifs <;> omega
    omega

#print axioms Describability.Interactive.stage_hits

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
theorem exists_stage_iff (q : List (ℕ × α) → ℕ) (σ : ℕ → α) (P : ℕ → Prop) :
    (∃ L, P (stage q σ L)) ↔ ∃ n, P n := by
  constructor
  · rintro ⟨L, h⟩; exact ⟨_, h⟩
  · rintro ⟨n, h⟩
    obtain ⟨L, hL, -⟩ := stage_hits q σ n
    exact ⟨L, hL ▸ h⟩

#print axioms Describability.Interactive.exists_stage_iff

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
theorem eventually_stage_iff (q : List (ℕ × α) → ℕ) (σ : ℕ → α) (P : ℕ → Prop) :
    (∃ s, ∀ t ≥ s, P (stage q σ t)) ↔ ∃ s, ∀ t ≥ s, P t := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨stage q σ s + 1, fun n hn => ?_⟩
    obtain ⟨L, hL, -⟩ := stage_hits q σ n
    have hsL : s ≤ L := by
      by_contra h
      have := stage_mono q σ (not_le.1 h).le
      omega
    exact hL ▸ hs L hsL
  · rintro ⟨s, hs⟩
    obtain ⟨L, hL⟩ := stage_unbounded q σ s
    exact ⟨L, fun t ht => hs _ (hL.trans (stage_mono q σ ht))⟩

#print axioms Describability.Interactive.eventually_stage_iff

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
/-- The simulation is computable, uniformly in a parameter of the rule. -/
theorem computable_simT {β : Type*} [Primcodable α] [Primcodable β]
    {q : β → List (ℕ × α) → ℕ} (hq : Computable₂ q) :
    Computable₂ fun (b : β) (l : List α) => simT (q b) l := by
  let S := (β × List α) × (ℕ × List (ℕ × α))
  have hqt : Computable fun s : S => q s.1.1 s.2.2 :=
    hq.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)
  have htk : Computable fun s : S => s.1.2.take (s.2.1 + 1) :=
    (Primrec.list_take.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)).to_comp
  have hget : Computable fun s : S => (s.1.2.take (s.2.1 + 1))[q s.1.1 s.2.2]? :=
    Primrec.list_getElem?.to_comp.comp htk hqt
  have happ : Computable₂ fun (s : S) (a : α) => s.2.2 ++ [(q s.1.1 s.2.2, a)] := by
    have h1 : Computable fun p : S × α => (q p.1.1.1 p.1.2.2, p.2) :=
      Computable.pair (hqt.comp Computable.fst) Computable.snd
    have h2 : Computable fun p : S × α => p.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    exact (Primrec.list_concat.to_comp.comp h2 h1 :)
  have hstep : Computable₂ fun (p : β × List α) (r : ℕ × List (ℕ × α)) =>
      stepT (q p.1) (p.2.take (r.1 + 1)) r.2 := by
    refine (Computable.option_casesOn hget (Computable.snd.comp Computable.snd) happ).of_eq
      fun s => ?_
    simp only [stepT]
    cases (s.1.2.take (s.2.1 + 1))[q s.1.1 s.2.2]? <;> rfl
  exact Computable.nat_rec (Computable.list_length.comp Computable.snd) (Computable.const [])
    hstep

#print axioms Describability.Interactive.computable_simT

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
theorem computable_simT_fixed [Primcodable α] {q : List (ℕ × α) → ℕ} (hq : Computable q) :
    Computable (simT q) :=
  (computable_simT (β := Unit) (q := fun _ => q) (hq.comp Computable.snd)).comp
    (Computable.const ()) Computable.id

#print axioms Describability.Interactive.computable_simT_fixed

/-! ## The passive observer as an interactive judge -/

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
/-- The rule "ask 0, 1, 2, … in turn" reproduces the passive observation. -/
theorem run_length (σ : ℕ → α) (n : ℕ) :
    (run List.length σ n).length = n ∧ (run List.length σ n).map Prod.snd = prefN σ n := by
  induction n with
  | zero => simp [run, prefN]
  | succ n ih => simp [run, ih.1, ih.2, prefN_succ]

#print axioms Describability.Interactive.run_length

-- Auxiliary lemma for the interactive model; no separate counterpart in the paper (formalization tool).
theorem computable_map_snd [Primcodable α] :
    Computable fun t : List (ℕ × α) => t.map Prod.snd :=
  (Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂).to_comp

#print axioms Describability.Interactive.computable_map_snd

end Simulation

/-! ## Memoryless respondents: interactive = passive -/

section Memoryless

variable {α : Type*}

/-- In the paper: Section 5.3, interactive observation, memoryless respondent, sure verification
by an arbitrary judge: adaptive questioning verifies exactly what passive observation does. (For
sure refutation apply it to the complement.) -/
theorem intSurelyVerifiable_iff (H : Set (ℕ → α)) :
    IntSurelyVerifiable H ↔ SurelyVerifiableN H := by
  constructor
  · rintro ⟨q, M, h⟩
    refine ⟨fun l => M (simT q l), fun σ => ?_⟩
    simp only [simT_prefN]
    rw [h, exists_stage_iff q σ fun n => M (run q σ n) = true]
  · rintro ⟨M, h⟩
    refine ⟨List.length, fun t => M (t.map Prod.snd), fun σ => ?_⟩
    simp only [(run_length σ _).2, h]

#print axioms Describability.Interactive.intSurelyVerifiable_iff

/-- In the paper: Section 5.3, interactive observation, memoryless respondent, verification in the
limit by an arbitrary judge. -/
theorem intLimitVerifiable_iff (H : Set (ℕ → α)) :
    IntLimitVerifiable H ↔ LimitVerifiableN H := by
  constructor
  · rintro ⟨q, M, h⟩
    refine ⟨fun l => M (simT q l), fun σ => ?_⟩
    simp only [simT_prefN]
    rw [h, eventually_stage_iff q σ fun n => M (run q σ n) = true]
  · rintro ⟨M, h⟩
    refine ⟨List.length, fun t => M (t.map Prod.snd), fun σ => ?_⟩
    simp only [(run_length σ _).2, h]

#print axioms Describability.Interactive.intLimitVerifiable_iff

/-- In the paper: Section 5.3, interactive observation, memoryless respondent, effective sure
verification: computable adaptive questioning verifies exactly what a computable passive method
does. -/
theorem intEffSurelyVerifiable_iff [Primcodable α] (H : Set (ℕ → α)) :
    IntEffSurelyVerifiable H ↔ EffSurelyVerifiableN H := by
  constructor
  · rintro ⟨q, M, hq, hM, h⟩
    refine ⟨fun l => M (simT q l), hM.comp (computable_simT_fixed hq), fun σ => ?_⟩
    simp only [simT_prefN]
    rw [h, exists_stage_iff q σ fun n => M (run q σ n) = true]
  · rintro ⟨M, hM, h⟩
    refine ⟨List.length, fun t => M (t.map Prod.snd), Computable.list_length,
      hM.comp computable_map_snd, fun σ => ?_⟩
    simp only [(run_length σ _).2, h]

#print axioms Describability.Interactive.intEffSurelyVerifiable_iff

/-- In the paper: Section 5.3, interactive observation, memoryless respondent, effective sure
refutation. -/
theorem intEffSurelyRefutable_iff [Primcodable α] (H : Set (ℕ → α)) :
    IntEffSurelyVerifiable Hᶜ ↔ EffSurelyRefutableN H :=
  intEffSurelyVerifiable_iff Hᶜ

#print axioms Describability.Interactive.intEffSurelyRefutable_iff

/-- In the paper: Section 5.3, interactive observation, memoryless respondent, effective
verification in the limit. -/
theorem intEffLimitVerifiable_iff [Primcodable α] (H : Set (ℕ → α)) :
    IntEffLimitVerifiable H ↔ EffLimitVerifiableN H := by
  constructor
  · rintro ⟨q, M, hq, hM, h⟩
    refine ⟨fun l => M (simT q l), hM.comp (computable_simT_fixed hq), fun σ => ?_⟩
    simp only [simT_prefN]
    rw [h, eventually_stage_iff q σ fun n => M (run q σ n) = true]
  · rintro ⟨M, hM, h⟩
    refine ⟨List.length, fun t => M (t.map Prod.snd), Computable.list_length,
      hM.comp computable_map_snd, fun σ => ?_⟩
    simp only [(run_length σ _).2, h]

#print axioms Describability.Interactive.intEffLimitVerifiable_iff

/-! ## Theorems 1, 2, 9 and Corollary 10 for the interactive judge -/

/-- In the paper: Theorem 1(a) for the interactive judge: every nonempty hypothesis that some
(arbitrary) adaptive judge surely verifies has a computable element. -/
theorem int_thm1a {H : Set Cantor} (hH : IntSurelyVerifiable H) (hne : H.Nonempty) :
    ∃ x ∈ H, Computable x :=
  thm1a_computable H ((intSurelyVerifiable_iff H).1 hH) hne

#print axioms Describability.Interactive.int_thm1a

/-- In the paper: Theorem 1(b) for the interactive judge: "the respondent is a machine" is neither
surely verifiable nor surely refutable by adaptive questioning. -/
theorem int_thm1b : ¬ IntSurelyVerifiable K ∧ ¬ IntSurelyVerifiable Kᶜ :=
  ⟨fun h => thm1b.1 ((intSurelyVerifiable_iff K).1 h),
    fun h => thm1b.2 ((intSurelyVerifiable_iff Kᶜ).1 h)⟩

#print axioms Describability.Interactive.int_thm1b

/-- In the paper: Theorem 2 for the interactive judge: no adaptive judge (computable or not)
settles permanently on "yes" exactly on the memoryless respondents that are not machines. -/
theorem int_thm2 : ¬ IntLimitVerifiable Kᶜ :=
  fun h => thm2 (((intLimitVerifiable_iff Kᶜ).1 h).imp fun _ hM ω => (hM ω).symm)

#print axioms Describability.Interactive.int_thm2

/-- In the paper: Theorem 9 for the interactive judge: a nonempty hypothesis that excludes all
machines and is tested by a computable adaptive judge (verified in the limit or surely refuted)
contains continuum many respondents. -/
theorem int_thm9 {H : Set Cantor} (hH : IntEffLimitVerifiable H ∨ IntEffSurelyVerifiable Hᶜ)
    (hne : H.Nonempty) (hK : ExcludesMachines H) : Cardinal.mk H = Cardinal.continuum := by
  rcases hH with h | h
  · exact thm9_limit ((intEffLimitVerifiable_iff H).1 h) hne hK
  · exact thm9_refutable ((intEffSurelyVerifiable_iff Hᶜ).1 h) hne hK

#print axioms Describability.Interactive.int_thm9

/-- In the paper: Corollary 10 for the interactive judge. -/
theorem int_cor10 {H : Set Cantor} (hne : H.Nonempty) (hK : ExcludesMachines H)
    (hlt : Cardinal.mk H < Cardinal.continuum) :
    ¬ IntEffLimitVerifiable H ∧ ¬ IntEffSurelyVerifiable Hᶜ :=
  ⟨fun h => hlt.ne (int_thm9 (Or.inl h) hne hK), fun h => hlt.ne (int_thm9 (Or.inr h) hne hK)⟩

#print axioms Describability.Interactive.int_cor10

/-- In the paper: Corollary 10 (KK_f) for the interactive judge: "the respondent answers exactly
the non-computable χ" is neither verifiable in the limit nor surely refutable by a computable
adaptive judge. -/
theorem int_cor10_singleton (χ : Cantor) (hχ : ¬ Computable χ) :
    ¬ IntEffLimitVerifiable {χ} ∧ ¬ IntEffSurelyVerifiable ({χ}ᶜ : Set Cantor) :=
  ⟨fun h => (cor10_singleton χ hχ).1 ((intEffLimitVerifiable_iff _).1 h),
    fun h => (cor10_singleton χ hχ).2 ((intEffSurelyVerifiable_iff _).1 h)⟩

#print axioms Describability.Interactive.int_cor10_singleton

/-! ## Theorem 14 for the interactive judge -/

/-- The value read off interactively: for the argument n the reader asks by the rule `q n` until
`out n` returns a value for the first time. -/
def IntReads (q : ℕ → List (ℕ × α) → ℕ) (out : ℕ → List (ℕ × α) → Option ℕ) (y : ℕ → α)
    (n v : ℕ) : Prop :=
  ∃ L, out n (run (q n) y L) = some v ∧ ∀ L' < L, out n (run (q n) y L') = none

/-- Interactive certification format: as `CertFormat`, but the value f(n) is read off by adaptive
questions. -/
def IntCertFormat [Primcodable α] (f : ℕ → ℕ) (q : ℕ → List (ℕ × α) → ℕ)
    (out : ℕ → List (ℕ × α) → Option ℕ) (H : Set (ℕ → α)) : Prop :=
  Computable₂ q ∧ Computable₂ out ∧ H.Nonempty ∧ ∀ y ∈ H, ∀ n, IntReads q out y n (f n)

-- Auxiliary lemma for the interactive Theorem 14; no separate counterpart in the paper (formalization tool).
/-- An interactive format is a (passive) format, with the same hypothesis H. -/
theorem certFormat_of_int [Primcodable α] {f : ℕ → ℕ} {q : ℕ → List (ℕ × α) → ℕ}
    {out : ℕ → List (ℕ × α) → Option ℕ} {H : Set (ℕ → α)} (h : IntCertFormat f q out H) :
    CertFormat f (fun l n => out n (simT (q n) l)) H := by
  obtain ⟨hq, ho, hne, hr⟩ := h
  refine ⟨?_, hne, fun y hy n => ?_⟩
  · exact (ho.comp Computable.snd ((computable_simT hq).comp Computable.snd Computable.fst) :)
  · obtain ⟨n₀, h1, h2⟩ := hr y hy n
    obtain ⟨L, hL, hlt⟩ := stage_hits (q n) y n₀
    refine ⟨L, ?_, fun L' hL' => ?_⟩
    · simp only [simT_prefN, hL, h1]
    · simp only [simT_prefN]
      exact h2 _ (hlt L' hL')

#print axioms Describability.Interactive.certFormat_of_int

-- Auxiliary lemma for the interactive Theorem 14; no separate counterpart in the paper (formalization tool).
/-- A (passive) format is an interactive format, with the same hypothesis H. -/
theorem int_of_certFormat [Primcodable α] {f : ℕ → ℕ} {Φ : List α → ℕ → Option ℕ}
    {H : Set (ℕ → α)} (h : CertFormat f Φ H) :
    IntCertFormat f (fun _ => List.length) (fun n t => Φ (t.map Prod.snd) n) H := by
  obtain ⟨hΦ, hne, hr⟩ := h
  refine ⟨Computable.list_length.comp Computable.snd,
    hΦ.comp (computable_map_snd.comp Computable.snd) Computable.fst, hne, fun y hy n => ?_⟩
  obtain ⟨L, h1, h2⟩ := hr y hy n
  exact ⟨L, by simp only [(run_length y _).2, h1], fun L' hL' => by
    simp only [(run_length y _).2, h2 L' hL']⟩

#print axioms Describability.Interactive.int_of_certFormat

/-- In the paper: Theorem 14 (with its converse) for the interactive judge: a function has a
certification format in which the reader asks adaptive questions and H is tested by a computable
adaptive judge (surely refuted or verified in the limit) exactly when it is hyperarithmetic. The
upper bound on what can be certified does not move. -/
theorem int_thm14_iff {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (q : ℕ → List (ℕ × ℕ) → ℕ) (out : ℕ → List (ℕ × ℕ) → Option ℕ)
      (H : Set (ℕ → ℕ)), IntCertFormat f q out H ∧
        (IntEffSurelyVerifiable Hᶜ ∨ IntEffLimitVerifiable H) := by
  constructor
  · intro hf
    obtain ⟨Φ, H, hF, hH⟩ := thm14_converse hf
    exact ⟨_, _, H, int_of_certFormat hF, Or.inl ((intEffSurelyRefutable_iff H).2 hH)⟩
  · rintro ⟨q, out, H, hF, hH⟩
    by_contra hf
    exact thm14b_special (α := ℕ) hf ⟨_, H, certFormat_of_int hF,
      hH.imp (intEffSurelyRefutable_iff H).1 (intEffLimitVerifiable_iff H).1⟩

#print axioms Describability.Interactive.int_thm14_iff

end Memoryless

/-! ## Respondents with memory -/

section Memory

variable {α : Type*}

/-- The transcript of a respondent with memory: the answer depends on the list of all questions
asked so far (the current one is the last). -/
def runM (q : List (ℕ × α) → ℕ) (σ : List ℕ → α) : ℕ → List (ℕ × α)
  | 0 => []
  | n + 1 => runM q σ n ++
      [(q (runM q σ n), σ ((runM q σ n).map Prod.fst ++ [q (runM q σ n)]))]

/-- The sequence of answers the judge with rule q receives from σ. -/
def answers (q : List (ℕ × α) → ℕ) (σ : List ℕ → α) (n : ℕ) : α :=
  σ ((runM q σ n).map Prod.fst ++ [q (runM q σ n)])

/-- The transcript rebuilt from the answers alone: the questions follow from the rule. -/
def rebuild (q : List (ℕ × α) → ℕ) (l : List α) : List (ℕ × α) :=
  Nat.rec [] (fun n t => (l[n]?).elim t fun a => t ++ [(q t, a)]) l.length

/-- The respondent that gives the n-th term of `a` as its n-th answer, whatever is asked. -/
def recite (a : ℕ → α) (h : List ℕ) : α := a (h.length - 1)

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
theorem length_runM (q : List (ℕ × α) → ℕ) (σ : List ℕ → α) (n : ℕ) :
    (runM q σ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runM, ih]

#print axioms Describability.Interactive.length_runM

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
theorem map_snd_runM (q : List (ℕ × α) → ℕ) (σ : List ℕ → α) (n : ℕ) :
    (runM q σ n).map Prod.snd = prefN (answers q σ) n := by
  induction n with
  | zero => simp [runM, prefN]
  | succ n ih => rw [prefN_succ, ← ih]; simp [runM, answers]

#print axioms Describability.Interactive.map_snd_runM

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
theorem rebuild_prefN (q : List (ℕ × α) → ℕ) (σ : List ℕ → α) (L : ℕ) :
    rebuild q (prefN (answers q σ) L) = runM q σ L := by
  have key : ∀ n ≤ L, Nat.rec (motive := fun _ => List (ℕ × α)) []
      (fun n t => ((prefN (answers q σ) L)[n]?).elim t fun a => t ++ [(q t, a)]) n
        = runM q σ n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hlt : n < L := by omega
      simp only at ih' ⊢
      rw [ih', getElem?_prefN]
      simp [hlt, runM, answers]
  have := key L le_rfl
  rw [rebuild, length_prefN]
  exact this

#print axioms Describability.Interactive.rebuild_prefN

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
theorem computable_rebuild [Primcodable α] {q : List (ℕ × α) → ℕ} (hq : Computable q) :
    Computable (rebuild q) := by
  let S := List α × (ℕ × List (ℕ × α))
  have ht : Computable fun s : S => s.2.2 := Computable.snd.comp Computable.snd
  have hget : Computable fun s : S => s.1[s.2.1]? :=
    Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
  have happ : Computable₂ fun (s : S) (a : α) => s.2.2 ++ [(q s.2.2, a)] := by
    have h1 : Computable fun p : S × α => (q p.1.2.2, p.2) :=
      Computable.pair (hq.comp (ht.comp Computable.fst)) Computable.snd
    exact (Primrec.list_concat.to_comp.comp (ht.comp Computable.fst) h1 :)
  have hstep : Computable₂ fun (l : List α) (r : ℕ × List (ℕ × α)) =>
      (l[r.1]?).elim r.2 fun a => r.2 ++ [(q r.2, a)] := by
    refine (Computable.option_casesOn hget ht happ).of_eq fun s => ?_
    simp only
    cases s.1[s.2.1]? <;> rfl
  exact Computable.nat_rec Computable.list_length (Computable.const []) hstep

#print axioms Describability.Interactive.computable_rebuild

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
/-- Every sequence of answers occurs, whatever the judge asks. -/
theorem answers_recite (q : List (ℕ × α) → ℕ) (a : ℕ → α) : answers q (recite a) = a := by
  funext n
  simp [answers, recite, length_runM]

#print axioms Describability.Interactive.answers_recite

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
theorem computable_recite [Primcodable α] {a : ℕ → α} (ha : Computable a) :
    Computable (recite a) :=
  ha.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)).to_comp

#print axioms Describability.Interactive.computable_recite

-- Auxiliary lemma for the interactive model with memory; no separate counterpart in the paper (formalization tool).
/-- The memoryless respondents are special respondents with memory: only the last question
counts. -/
theorem runM_memoryless (q : List (ℕ × α) → ℕ) (σ : ℕ → α) (n : ℕ) :
    runM q (fun h => σ (h.getLastD 0)) n = run q σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runM, run, ih, List.getLastD_concat]

#print axioms Describability.Interactive.runM_memoryless

/-- In the paper: Section 5.3, interactive observation, respondent with memory: a judge with the
rule q can surely verify exactly the hypotheses "the answer sequence belongs to A" with A
passively surely verifiable. -/
theorem memory_surely_iff (q : List (ℕ × α) → ℕ) (H : Set (List ℕ → α)) :
    (∃ M : List (ℕ × α) → Bool, ∀ σ, σ ∈ H ↔ ∃ n, M (runM q σ n) = true) ↔
      ∃ A : Set (ℕ → α), SurelyVerifiableN A ∧ H = answers q ⁻¹' A := by
  constructor
  · rintro ⟨M, h⟩
    refine ⟨{a | ∃ n, M (rebuild q (prefN a n)) = true}, ⟨fun l => M (rebuild q l), fun _ =>
      Iff.rfl⟩, ?_⟩
    ext σ
    simp only [h, mem_preimage, mem_ofPred_eq, rebuild_prefN]
  · rintro ⟨A, ⟨M, hM⟩, rfl⟩
    exact ⟨fun t => M (t.map Prod.snd), fun σ => by simp only [mem_preimage, hM, map_snd_runM]⟩

#print axioms Describability.Interactive.memory_surely_iff

/-- In the paper: Section 5.3, interactive observation, respondent with memory: the same for
verification in the limit. -/
theorem memory_limit_iff (q : List (ℕ × α) → ℕ) (H : Set (List ℕ → α)) :
    (∃ M : List (ℕ × α) → Bool, ∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (runM q σ t) = true) ↔
      ∃ A : Set (ℕ → α), LimitVerifiableN A ∧ H = answers q ⁻¹' A := by
  constructor
  · rintro ⟨M, h⟩
    refine ⟨{a | ∃ s, ∀ t ≥ s, M (rebuild q (prefN a t)) = true}, ⟨fun l => M (rebuild q l),
      fun _ => Iff.rfl⟩, ?_⟩
    ext σ
    simp only [h, mem_preimage, mem_ofPred_eq, rebuild_prefN]
  · rintro ⟨A, ⟨M, hM⟩, rfl⟩
    exact ⟨fun t => M (t.map Prod.snd), fun σ => by simp only [mem_preimage, hM, map_snd_runM]⟩

#print axioms Describability.Interactive.memory_limit_iff

/-- In the paper: Section 5.3, interactive observation, respondent with memory: the effective
version of `memory_surely_iff`, for a computable rule. -/
theorem memory_effSurely_iff [Primcodable α] {q : List (ℕ × α) → ℕ} (hq : Computable q)
    (H : Set (List ℕ → α)) :
    (∃ M : List (ℕ × α) → Bool, Computable M ∧ ∀ σ, σ ∈ H ↔ ∃ n, M (runM q σ n) = true) ↔
      ∃ A : Set (ℕ → α), EffSurelyVerifiableN A ∧ H = answers q ⁻¹' A := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨{a | ∃ n, M (rebuild q (prefN a n)) = true}, ⟨fun l => M (rebuild q l),
      hM.comp (computable_rebuild hq), fun _ => Iff.rfl⟩, ?_⟩
    ext σ
    simp only [h, mem_preimage, mem_ofPred_eq, rebuild_prefN]
  · rintro ⟨A, ⟨M, hM, h⟩, rfl⟩
    exact ⟨fun t => M (t.map Prod.snd), hM.comp computable_map_snd, fun σ => by
      simp only [mem_preimage, h, map_snd_runM]⟩

#print axioms Describability.Interactive.memory_effSurely_iff

/-- In the paper: Section 5.3, interactive observation, respondent with memory: the effective
version of `memory_limit_iff`, for a computable rule. -/
theorem memory_effLimit_iff [Primcodable α] {q : List (ℕ × α) → ℕ} (hq : Computable q)
    (H : Set (List ℕ → α)) :
    (∃ M : List (ℕ × α) → Bool, Computable M ∧
        ∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (runM q σ t) = true) ↔
      ∃ A : Set (ℕ → α), EffLimitVerifiableN A ∧ H = answers q ⁻¹' A := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨{a | ∃ s, ∀ t ≥ s, M (rebuild q (prefN a t)) = true}, ⟨fun l => M (rebuild q l),
      hM.comp (computable_rebuild hq), fun _ => Iff.rfl⟩, ?_⟩
    ext σ
    simp only [h, mem_preimage, mem_ofPred_eq, rebuild_prefN]
  · rintro ⟨A, ⟨M, hM, h⟩, rfl⟩
    exact ⟨fun t => M (t.map Prod.snd), hM.comp computable_map_snd, fun σ => by
      simp only [mem_preimage, h, map_snd_runM]⟩

#print axioms Describability.Interactive.memory_effLimit_iff

/-! ### What the judge cannot see: the branches not taken -/

/-- In the paper: Section 5.3, interactive observation, respondent with memory: for every rule q
and every respondent σ there is a *non-computable* respondent with exactly the same transcripts.
(It differs from σ only on conversations that begin with a question the judge does not ask
first.) -/
theorem memory_invisible (q : List (ℕ × Bool) → ℕ) (σ : List ℕ → Bool) :
    ∃ σ' : List ℕ → Bool, ¬ Computable σ' ∧ ∀ n, runM q σ' n = runM q σ n := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Cantor, ¬ Computable χ := by
    by_contra h
    push Not at h
    exact not_countable_of_isOpen univ isOpen_univ univ_nonempty
      (countable_K.mono fun ω _ => h ω)
  let σ' : List ℕ → Bool := fun h => if h.headI = q [] + 1 then χ h.length else σ h
  refine ⟨σ', fun hc => hχ ?_, fun n => ?_⟩
  · -- χ is read off on the conversations q[]+1, 0, 0, …
    have h1 : Computable fun n : ℕ => (q [] + 1) :: List.replicate (n - 1) 0 := by
      have h2 : Primrec fun n : ℕ => (List.range (n - 1)).map fun _ => 0 :=
        Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.id
          (Primrec.const 1))) (Primrec.const 0).to₂
      refine (Primrec.list_cons.comp (Primrec.const (q [] + 1)) h2).to_comp.of_eq fun n => ?_
      simp
    have h3 : Computable fun n : ℕ => if n = 0 then χ 0 else
        σ' ((q [] + 1) :: List.replicate (n - 1) 0) :=
      (Computable.cond (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).to_comp
        (Computable.const (χ 0)) (hc.comp h1)).of_eq fun n => by
          by_cases h : n = 0 <;> simp [h]
    refine h3.of_eq fun n => ?_
    rcases n with _ | n <;> simp [σ']
  · -- along the branch the first question is q []
    have hhead : ∀ m, ((runM q σ m).map Prod.fst ++ [q (runM q σ m)]).headI = q [] := by
      intro m
      induction m with
      | zero => simp [runM]
      | succ m ih =>
        rw [runM]
        cases h : runM q σ m with
        | nil => simp
        | cons c t => rw [h] at ih; simpa using ih
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runM, runM, ih]
      have h := hhead n
      have : σ' ((runM q σ n).map Prod.fst ++ [q (runM q σ n)]) =
          σ ((runM q σ n).map Prod.fst ++ [q (runM q σ n)]) := by
        simp only [σ', h]
        simp
      rw [this]

#print axioms Describability.Interactive.memory_invisible

/-- In the paper: Theorem 2 for respondents with memory, "machine" meant for σ as a whole: not
even the whole infinite transcript decides whether σ is computable. For no rule q and no
criterion J on infinite transcripts does J hold exactly for the non-computable respondents. -/
theorem memory_global (q : List (ℕ × Bool) → ℕ) (J : (ℕ → List (ℕ × Bool)) → Prop) :
    ¬ ∀ σ : List ℕ → Bool, J (runM q σ) ↔ ¬ Computable σ := by
  intro h
  let σ : List ℕ → Bool := fun _ => false
  obtain ⟨σ', hσ', he⟩ := memory_invisible q σ
  have h1 := (h σ').2 hσ'
  rw [show runM q σ' = runM q σ from funext he] at h1
  exact (h σ).1 h1 (Computable.const false)

#print axioms Describability.Interactive.memory_global

/-- In the paper: Theorem 1(a) for respondents with memory: every nonempty hypothesis that a judge
(q, M) surely verifies contains a respondent that is computable as a whole. The rule q is
arbitrary, and the demon may know it. -/
theorem memory_thm1a (q : List (ℕ × Bool) → ℕ) (M : List (ℕ × Bool) → Bool)
    (H : Set (List ℕ → Bool)) (hH : ∀ σ, σ ∈ H ↔ ∃ n, M (runM q σ n) = true)
    (hne : H.Nonempty) : ∃ σ ∈ H, Computable σ := by
  obtain ⟨A, hA, rfl⟩ := (memory_surely_iff q H).1 ⟨M, hH⟩
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨a, ha, hac⟩ := thm1a_computable A hA ⟨_, hσ⟩
  exact ⟨recite a, by rw [mem_preimage, answers_recite]; exact ha, computable_recite hac⟩

#print axioms Describability.Interactive.memory_thm1a

/-- In the paper: Theorem 2 for respondents with memory. No judge (q, M), computable or not,
* refrains from settling on "yes" for every respondent that is a machine (as a whole), and
* settles on "yes" for every respondent whose answers *to this very judge* are not computable.

So the failure is not only due to the unseen branches: it remains when non-computability shows in
the transcript itself. -/
theorem memory_thm2 (q : List (ℕ × Bool) → ℕ) (M : List (ℕ × Bool) → Bool) :
    ¬ ((∀ σ, Computable σ → ¬ ∃ N, ∀ n ≥ N, M (runM q σ n) = true) ∧
      ∀ σ, ¬ Computable (answers q σ) → ∃ N, ∀ n ≥ N, M (runM q σ n) = true) := by
  rintro ⟨h1, h2⟩
  refine thm2 ⟨fun l => M (rebuild q l), fun a => ?_⟩
  have e : ∀ n, rebuild q (pref a n) = runM q (recite a) n := fun n => by
    rw [← rebuild_prefN, answers_recite]; rfl
  simp only [e]
  constructor
  · intro h hK
    exact h1 _ (computable_recite hK) h
  · intro h
    exact h2 _ (by rw [answers_recite]; exact h)

#print axioms Describability.Interactive.memory_thm2

/-! ### Theorems 9 and 14, Corollary 10 (singleton case) -/

/-- In the paper: Theorem 9 for respondents with memory: if a nonempty hypothesis H contains no
machine and a computable judge verifies it in the limit, then the judge receives continuum many
different answer sequences from the elements of H. -/
theorem memory_thm9_limit {q : List (ℕ × Bool) → ℕ} (hq : Computable q)
    {M : List (ℕ × Bool) → Bool} (hM : Computable M) {H : Set (List ℕ → Bool)}
    (hH : ∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (runM q σ t) = true) (hne : H.Nonempty)
    (hK : ∀ σ ∈ H, ¬ Computable σ) :
    Cardinal.mk (answers q '' H) = Cardinal.continuum := by
  obtain ⟨A, hA, rfl⟩ := (memory_effLimit_iff hq H).1 ⟨M, hM, hH⟩
  have hsurj : Function.Surjective (answers q) := fun a => ⟨recite a, answers_recite q a⟩
  rw [image_preimage_eq A hsurj]
  obtain ⟨σ, hσ⟩ := hne
  refine thm9_limit hA ⟨_, hσ⟩ fun a ha hc => hK (recite a) ?_ (computable_recite hc)
  rw [mem_preimage, answers_recite]
  exact ha

#print axioms Describability.Interactive.memory_thm9_limit

/-- In the paper: Theorem 9 for respondents with memory, sure refutation. -/
theorem memory_thm9_refutable {q : List (ℕ × Bool) → ℕ} (hq : Computable q)
    {M : List (ℕ × Bool) → Bool} (hM : Computable M) {H : Set (List ℕ → Bool)}
    (hH : ∀ σ, σ ∉ H ↔ ∃ n, M (runM q σ n) = true) (hne : H.Nonempty)
    (hK : ∀ σ ∈ H, ¬ Computable σ) :
    Cardinal.mk (answers q '' H) = Cardinal.continuum := by
  obtain ⟨A, hA, hHA⟩ := (memory_effSurely_iff hq Hᶜ).1 ⟨M, hM, hH⟩
  have hH' : H = answers q ⁻¹' Aᶜ := by rw [preimage_compl, ← hHA, compl_compl]
  subst hH'
  have hsurj : Function.Surjective (answers q) := fun a => ⟨recite a, answers_recite q a⟩
  rw [image_preimage_eq Aᶜ hsurj]
  obtain ⟨σ, hσ⟩ := hne
  refine thm9_refutable (H := Aᶜ) ?_ ⟨_, hσ⟩ fun a ha hc =>
    hK (recite a) ?_ (computable_recite hc)
  · rw [EffSurelyRefutable, compl_compl]; exact hA
  · rw [mem_preimage, answers_recite]
    exact ha

#print axioms Describability.Interactive.memory_thm9_refutable

/-- In the paper: Corollary 10 (KK_f) for respondents with memory, in a stronger form: with yes/no
answers and without restarting the respondent no hypothesis naming a single respondent σ is testable
by any judge in any sense, not even for a
computable σ, because other respondents have the same transcript. -/
theorem memory_singleton (q : List (ℕ × Bool) → ℕ) (σ : List ℕ → Bool)
    (J : (ℕ → List (ℕ × Bool)) → Prop) : ¬ ∀ τ : List ℕ → Bool, J (runM q τ) ↔ τ = σ := by
  intro h
  -- the flipped variant off the branch
  let τ : List ℕ → Bool := fun l => if l.headI = q [] + 1 then !σ l else σ l
  have hτ : ∀ n, runM q τ n = runM q σ n := by
    have hhead : ∀ m, ((runM q σ m).map Prod.fst ++ [q (runM q σ m)]).headI = q [] := by
      intro m
      induction m with
      | zero => simp [runM]
      | succ m ih =>
        rw [runM]
        cases h : runM q σ m with
        | nil => simp
        | cons c t => rw [h] at ih; simpa using ih
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runM, runM, ih]
      have h := hhead n
      simp only [τ, h]
      simp
  have h2 : τ = σ := (h τ).1 (by
    rw [show runM q τ = runM q σ from funext hτ]; exact (h σ).2 rfl)
  have := congrFun h2 [q [] + 1]
  simp [τ] at this

#print axioms Describability.Interactive.memory_singleton

/-- In the paper: Theorem 14 (with its converse) for respondents with memory: a function can be
read off (by a computable Φ) from the answers of every respondent in a nonempty hypothesis that a
computable judge surely refutes exactly when it is hyperarithmetic. -/
theorem memory_thm14_iff {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (q : List (ℕ × ℕ) → ℕ) (M : List (ℕ × ℕ) → Bool)
      (Φ : List ℕ → ℕ → Option ℕ) (H : Set (List ℕ → ℕ)), Computable q ∧ Computable M ∧
        Computable₂ Φ ∧ H.Nonempty ∧ (∀ σ, σ ∉ H ↔ ∃ n, M (runM q σ n) = true) ∧
          ∀ σ ∈ H, ∀ n, Outputs Φ (answers q σ) n (f n) := by
  constructor
  · intro hf
    obtain ⟨Φ, A, ⟨hΦ, ⟨a, ha⟩, hv⟩, M, hM, hA⟩ := thm14_converse hf
    refine ⟨List.length, fun t => M (t.map Prod.snd), Φ, answers List.length ⁻¹' A,
      Computable.list_length, hM.comp computable_map_snd, hΦ, ⟨recite a, ?_⟩, fun σ => ?_,
      fun σ hσ n => hv _ hσ n⟩
    · rw [mem_preimage, answers_recite]; exact ha
    · simp only [map_snd_runM]; exact hA _
  · rintro ⟨q, M, Φ, H, hq, hM, hΦ, ⟨σ₀, hσ₀⟩, hH, hv⟩
    obtain ⟨A, hA, hHA⟩ := (memory_effSurely_iff hq Hᶜ).1 ⟨M, hM, hH⟩
    have hmem : ∀ σ, σ ∈ H ↔ answers q σ ∉ A := fun σ => by
      have : σ ∈ Hᶜ ↔ answers q σ ∈ A := by rw [hHA]; rfl
      rw [← this, notMem_compl_iff]
    have hF : CertFormat f Φ Aᶜ := by
      refine ⟨hΦ, ⟨_, (hmem σ₀).1 hσ₀⟩, fun a ha n => ?_⟩
      have := hv (recite a) ((hmem _).2 (by rw [answers_recite]; exact ha)) n
      rwa [answers_recite] at this
    have hR : EffSurelyRefutableN Aᶜ := by
      obtain ⟨M', hM', h'⟩ := hA
      exact ⟨M', hM', fun y => by rw [notMem_compl_iff]; exact h' y⟩
    exact hyperarithmetic_of_format hF (sigma11Cl_of_refutable hR)

#print axioms Describability.Interactive.memory_thm14_iff

/-! ### A judge who can rewind the respondent -/

/-- In the paper: Section 5.3, interactive observation: if the judge may restart the respondent
with memory and put any finite sequence of questions, then σ is a memoryless respondent whose
questions are the (coded) conversations. Theorem 2 holds for this stronger judge too, now for σ
as a whole. -/
theorem rewind_thm2 (q : List (ℕ × Bool) → ℕ) (M : List (ℕ × Bool) → Bool) :
    ¬ ∀ σ : List ℕ → Bool,
      (∃ N, ∀ n ≥ N, M (run q (fun c => σ (Denumerable.ofNat (List ℕ) c)) n) = true) ↔
        ¬ Computable σ := by
  intro h
  refine int_thm2 ⟨q, M, fun ω => ?_⟩
  have h1 := h fun l => ω (Encodable.encode l)
  simp only [Denumerable.encode_ofNat] at h1
  rw [h1]
  refine not_congr ⟨fun hc => hc.comp Computable.encode, fun hc => ?_⟩
  exact (hc.comp (Computable.ofNat (List ℕ))).of_eq fun n => by simp

#print axioms Describability.Interactive.rewind_thm2

end Memory

end Describability.Interactive
