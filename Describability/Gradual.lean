import Describability.MachineSide

/-!
# Gradual verification and the judge with coin tosses

Kelly (1996), Section 3.6, pp. 66-69: a method verifies a hypothesis *gradually* if it answers with
numbers between 0 and 1 (degrees of confidence) and these tend to 1 exactly if the hypothesis is
true. The hypotheses so verified are the Π⁰₃ sets (Proposition 4.22, p. 113), effectively the
lightface Π⁰₃ sets (Proposition 7.9(c), p. 170).

**Result.** Gradual verification and verification with probability 1 by a judge with coin tosses
are the same notion, for arbitrary methods (`gradual_iff_almostSure`) and for computable ones
(`effGradual_iff_almostSure`). Both proofs go through the common normal form "for every e, V e
settles on yes" (`gradual_normal`, `effGradual_iff`, and `almostSure_iff`, `effAlmostSure_iff` of
`RandomJudge.lean`).

**For the machines.** No computable method verifies K gradually (`K_not_effGradual`), but some
computable method verifies ¬K gradually, that is, refutes K gradually (`notK_effGradual`). So the
printed text of Kelly's Exercise 7.13 ("h_comp is not gradually refutable", pp. 188-189) cannot be
meant literally; "not gradually verifiable" is what Proposition 7.12 gives, and it is what is
proved here directly.
-/

namespace Describability.Gradual

open MeasureTheory Set Filter Topology
open Describability.CantorSpace Describability.Interactive Describability.RandomJudge
open Describability.MachineSide

variable {α : Type*}

/-- H is gradually verified by some method: its answers are rational numbers between 0 and 1, and
they tend to 1 exactly on H (Kelly 1996, p. 66). -/
def GradVerifiable (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → ℚ, (∀ l, 0 ≤ M l ∧ M l ≤ 1) ∧
    ∀ y, y ∈ H ↔ Tendsto (fun t => M (prefN y t)) atTop (𝓝 1)

/-- H is gradually verified by a computable method: the numerator a(l) and the denominator b(l) + 1
of the answer are computable from l. (Mathlib's `Primcodable ℚ` comes from
an abstract enumeration of ℚ, so computability is stated through numerator and denominator.) -/
def EffGradVerifiable [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ a b : List α → ℕ, Computable a ∧ Computable b ∧ (∀ l, a l ≤ b l + 1) ∧
    ∀ y, y ∈ H ↔ Tendsto (fun t => (a (prefN y t) : ℚ) / (b (prefN y t) + 1)) atTop (𝓝 1)

/-- A computable method is a method. -/
theorem EffGradVerifiable.grad [Primcodable α] {H : Set (ℕ → α)} (h : EffGradVerifiable H) :
    GradVerifiable H := by
  obtain ⟨a, b, -, -, hab, hs⟩ := h
  refine ⟨fun l => (a l : ℚ) / (b l + 1), fun l => ⟨by positivity, ?_⟩, hs⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hab l

#print axioms Describability.Gradual.EffGradVerifiable.grad

-- Auxiliary lemma for gradual verification; no separate counterpart in the paper (formalization tool).
/-- Numbers of [0, 1] tend to 1 exactly if for every e they are eventually above e/(e+1). -/
theorem tendsto_one_iff {u : ℕ → ℚ} (hu : ∀ t, u t ≤ 1) : Tendsto u atTop (𝓝 1) ↔
    ∀ e : ℕ, ∃ s, ∀ t ≥ s, (e : ℚ) / (e + 1) < u t := by
  constructor
  · intro h e
    have he : (e : ℚ) / (e + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact eventually_atTop.1 (h.eventually (lt_mem_nhds he))
  · intro h
    rw [tendsto_order]
    refine ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun t => (hu t).trans_lt hc⟩
    obtain ⟨e, he⟩ := ((tendsto_natCast_div_add_atTop (1 : ℚ)).eventually (lt_mem_nhds hc)).exists
    obtain ⟨s, hs⟩ := h e
    exact eventually_atTop.2 ⟨s, fun t ht => he.trans (hs t ht)⟩

#print axioms Describability.Gradual.tendsto_one_iff

/-- The number of the leading rules V 0, V 1, … (at most as many as answers seen) that say "yes". -/
def lead (V : ℕ → List α → Bool) (l : List α) : ℕ :=
  ((List.range l.length).takeWhile fun e => V e l).length

-- Auxiliary lemma for gradual verification; no separate counterpart in the paper (formalization tool).
theorem lt_lead_iff (V : ℕ → List α → Bool) (l : List α) (e : ℕ) :
    e < lead V l ↔ e < l.length ∧ ∀ i ≤ e, V i l = true := by
  have key : ∀ n, e < ((List.range n).takeWhile fun e => V e l).length ↔
      e < n ∧ ∀ i ≤ e, V i l = true := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.takeWhile_append]
      split_ifs with h
      · have hall : ∀ i < n, V i l = true := by
          have h1 := List.takeWhile_eq_self_iff.1
            ((List.takeWhile_prefix (l := List.range n) fun e => V e l).eq_of_length h)
          intro i hi
          simpa using h1 i (List.mem_range.2 hi)
        cases hn : V n l
        · simp only [List.takeWhile_cons, hn, Bool.false_eq_true, ite_false, List.append_nil,
            List.length_range]
          constructor
          · exact fun he => ⟨by omega, fun i hi => hall i (by omega)⟩
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | rfl
            · exact h3
            · rw [h2 _ le_rfl] at hn; exact Bool.noConfusion hn
        · simp only [List.takeWhile_cons, hn, ite_true, List.takeWhile_nil, List.length_append,
            List.length_range, List.length_singleton]
          refine ⟨fun he => ⟨he, fun i hi => ?_⟩, fun he => he.1⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (lt_of_le_of_lt hi he) with h3 | rfl
          · exact hall i h3
          · exact hn
      · rw [ih]
        refine ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
        by_contra hge
        have hen : e = n := by omega
        subst hen
        refine h ?_
        rw [List.takeWhile_eq_self_iff.2]
        intro i hi
        exact h2 i (List.mem_range.1 hi).le
  exact key l.length

#print axioms Describability.Gradual.lt_lead_iff

-- Auxiliary lemma for gradual verification; no separate counterpart in the paper (formalization tool).
/-- The confidence k/(k+1), k = number of leading rules that say "yes", tends to 1 exactly if every
rule settles on "yes". -/
theorem tendsto_lead_iff (V : ℕ → List α → Bool) (y : ℕ → α) :
    Tendsto (fun t => (lead V (prefN y t) : ℚ) / (lead V (prefN y t) + 1)) atTop (𝓝 1) ↔
      ∀ e, ∃ s, ∀ t ≥ s, V e (prefN y t) = true := by
  rw [tendsto_one_iff fun t => by rw [div_le_one (by positivity)]; linarith]
  have hlt : ∀ e t : ℕ, (e : ℚ) / (e + 1) < (lead V (prefN y t) : ℚ) / (lead V (prefN y t) + 1) ↔
      e < lead V (prefN y t) := by
    intro e t
    rw [div_lt_div_iff₀ (by positivity) (by positivity), ← Nat.cast_lt (α := ℚ)]
    constructor <;> intro h <;> nlinarith
  simp only [hlt, lt_lead_iff, length_prefN]
  constructor
  · intro h e
    obtain ⟨s, hs⟩ := h e
    exact ⟨s, fun t ht => (hs t ht).2 e le_rfl⟩
  · intro h e
    choose s hs using h
    refine ⟨max (e + 1) ((Finset.range (e + 1)).sup s), fun t ht => ⟨by omega, fun i hi => ?_⟩⟩
    have := Finset.le_sup (f := s) (Finset.mem_range.2 (show i < e + 1 by omega))
    exact hs i t (by omega)

#print axioms Describability.Gradual.tendsto_lead_iff

/-- Normal form of gradual verification by an arbitrary method: a sequence of rules, all of which
settle on "yes" exactly on H.

Label: known (Kelly 1996, Proposition 4.22, p. 113). -/
theorem gradual_normal (H : Set (ℕ → α)) : GradVerifiable H ↔
    ∃ V : ℕ → List α → Bool, ∀ y, y ∈ H ↔ ∀ e, ∃ s, ∀ t ≥ s, V e (prefN y t) = true := by
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨fun e l => decide ((e : ℚ) / (e + 1) < M l), fun y => ?_⟩
    rw [h, tendsto_one_iff fun t => (hM _).2]
    simp only [decide_eq_true_eq]
  · rintro ⟨V, h⟩
    refine ⟨fun l => (lead V l : ℚ) / (lead V l + 1), fun l => ⟨by positivity, ?_⟩, fun y => ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [h, tendsto_lead_iff]

#print axioms Describability.Gradual.gradual_normal

/-- Gradual verification by an arbitrary method is the same as verification with probability 1 by an
arbitrary judge with coin tosses.

Label: both sides are Π⁰₃ (Kelly 1996, Proposition 4.22, p. 113; `almostSure_iff`); for the
connection we found no earlier source. -/
theorem gradual_iff_almostSure (H : Set (ℕ → α)) : GradVerifiable H ↔ AlmostSureVerifiable H := by
  rw [gradual_normal, almostSure_iff]
  constructor
  · rintro ⟨V, h⟩
    refine ⟨fun e => {y | ∃ s, ∀ t ≥ s, V e (prefN y t) = true}, fun e => ⟨V e, fun y => Iff.rfl⟩,
      ?_⟩
    ext y
    rw [h, mem_iInter]
    rfl
  · rintro ⟨A, hA, rfl⟩
    choose V hV using hA
    exact ⟨V, fun y => by rw [mem_iInter]; exact forall_congr' fun e => hV e y⟩

#print axioms Describability.Gradual.gradual_iff_almostSure

section Effective

variable [Primcodable α]

omit [Primcodable α] in
-- Auxiliary lemma for gradual verification; no separate counterpart in the paper (formalization tool).
theorem lead_eq_count (V : ℕ → List α → Bool) (l : List α) :
    lead V l = ((List.range l.length).filter fun e =>
      (List.range (e + 1)).all fun i => V i l).length := by
  have h1 : (List.range l.length).filter (fun e => (List.range (e + 1)).all fun i => V i l) =
      (List.range l.length).filter fun e => decide (e < lead V l) := by
    refine List.filter_congr fun e he => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, lt_lead_iff]
    simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨List.mem_range.1 he, h⟩, fun h => h.2⟩
  have hle : lead V l ≤ l.length := by
    have := (List.takeWhile_prefix (l := List.range l.length) fun e => V e l).length_le
    simpa [lead] using this
  have h2 : ∀ n k, k ≤ n → ((List.range n).filter fun e => decide (e < k)).length = k := by
    intro n
    induction n with
    | zero => intro k hk; simp; omega
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.filter_append, List.length_append]
      rcases Nat.lt_or_ge n k with h | h
      · have hk' : k = n + 1 := by omega
        subst hk'
        have : (List.range n).filter (fun e => decide (e < n + 1)) = List.range n :=
          List.filter_eq_self.2 fun e he => by
            have := List.mem_range.1 he
            exact decide_eq_true (by omega)
        rw [this]; simp
      · rw [ih k h]; simp [Nat.not_lt.2 h]
  rw [h1, h2 _ _ hle]

#print axioms Describability.Gradual.lead_eq_count

-- Auxiliary lemma for gradual verification; no separate counterpart in the paper (formalization tool).
theorem computable_lead {V : ℕ → List α → Bool} (hV : Computable₂ V) : Computable (lead V) := by
  have hp : Computable₂ fun (l : List α) (e : ℕ) => (List.range (e + 1)).all fun i => V i l :=
    computable_list_all (f := fun p : List α × ℕ => List.range (p.2 + 1))
      (p := fun p i => V i p.1)
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)).to_comp
      (hV.comp Computable.snd (Computable.fst.comp Computable.fst))
  -- count by primitive recursion on the length
  have hstep : Computable₂ fun (l : List α) (q : ℕ × ℕ) =>
      bif (List.range (q.1 + 1)).all fun i => V i l then q.2 + 1 else q.2 :=
    Computable.cond (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.succ.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec (f := fun l : List α => l.length) (g := fun _ => 0)
    Computable.list_length (Computable.const 0) hstep).of_eq fun l => ?_
  rw [lead_eq_count]
  have : ∀ n, (Nat.rec (motive := fun _ => ℕ) 0 (fun e IH =>
      bif (List.range (e + 1)).all fun i => V i l then IH + 1 else IH) n) =
      ((List.range n).filter fun e => (List.range (e + 1)).all fun i => V i l).length := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ (n := n), List.filter_append, List.length_append, ← ih]
      cases h : (List.range (n + 1)).all fun i => V i l <;> simp [h]
  exact this _

#print axioms Describability.Gradual.computable_lead

/-- Normal form of gradual verification by a computable method: a computable sequence of rules, all
of which settle on "yes" exactly on H.

Label: known (Kelly 1996, Proposition 7.9(c), p. 170, and its proof, pp. 171-172). -/
theorem effGradual_iff (H : Set (ℕ → α)) : EffGradVerifiable H ↔
    ∃ V : ℕ → List α → Bool, Computable₂ V ∧
      ∀ y, y ∈ H ↔ ∀ e, ∃ s, ∀ t ≥ s, V e (prefN y t) = true := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨fun e l => decide (e * (b l + 1) < a l * (e + 1)), ?_, fun y => ?_⟩
    · exact Primrec.nat_lt.decide.to_comp.comp
        (Primrec.nat_mul.to_comp.comp Computable.fst
          (Computable.succ.comp (hb.comp Computable.snd)))
        (Primrec.nat_mul.to_comp.comp (ha.comp Computable.snd)
          (Computable.succ.comp Computable.fst))
    · rw [h, tendsto_one_iff fun t => by
        rw [div_le_one (by positivity)]; exact_mod_cast hab _]
      refine forall_congr' fun e => exists_congr fun s => forall₂_congr fun t _ => ?_
      rw [decide_eq_true_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast Iff.rfl
  · rintro ⟨V, hV, h⟩
    exact ⟨lead V, lead V, computable_lead hV, computable_lead hV, fun l => Nat.le_succ _,
      fun y => by rw [h, tendsto_lead_iff]⟩

#print axioms Describability.Gradual.effGradual_iff

/-- Gradual verification by a computable method is the same as verification with probability 1 by a
computable judge with coin tosses.

Label: both sides are lightface Π⁰₃ (Kelly 1996, Proposition 7.9(c), p. 170; `effAlmostSure_iff`);
for the connection we found no earlier source. -/
theorem effGradual_iff_almostSure (H : Set (ℕ → α)) :
    EffGradVerifiable H ↔ EffAlmostSureVerifiable H := by
  rw [effGradual_iff, effAlmostSure_iff]

#print axioms Describability.Gradual.effGradual_iff_almostSure

end Effective

/-- Some computable method verifies "the respondent is not a machine" gradually (that is, it refutes
K gradually).

Label: known (Kelly 1996, Propositions 7.9(c) and 7.12: K ∈ Σ⁰₃). -/
theorem notK_effGradual : EffGradVerifiable (Kᶜ : Set Cantor) :=
  (effGradual_iff_almostSure _).2 almostSure_notK

#print axioms Describability.Gradual.notK_effGradual

/-- No computable method verifies "the respondent is a machine" gradually.

Label: known (Kelly 1996, Propositions 7.9(c) and 7.12: K ∉ Π⁰₃; Exercise 7.6, p. 187). -/
theorem K_not_effGradual : ¬ EffGradVerifiable K := fun h =>
  K_not_effAlmostSure ((effGradual_iff_almostSure _).1 h)

#print axioms Describability.Gradual.K_not_effGradual

end Describability.Gradual
