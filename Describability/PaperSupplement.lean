import Describability.BellStatRandom
import Describability.BellRandom
import Describability.RandomInteractive
import Describability.Lemma11

/-!
# Supplements after the comparison with the text of the paper

Round 16 compared the paper (English version 1.0, December 2026) with the Lean statements. This file
holds the parts of the paper's sentences that followed from existing theorems but were not stated on
their own, and the exact form of Theorem 19(c) and (d), whose wording in the paper needs one more
hypothesis each. Theorem 3 for the usual Kolmogorov complexity is in `ChaitinOptimal.lean`.
No earlier theorem is changed.
-/

open MeasureTheory Set Filter

namespace Describability

open CantorSpace

/-- In the paper: Lemma 11, second half: the complement of T is computably enumerable, as a statement
about sets (`lemma11b` gives the search that enumerates it).

Label: known; Lemma 11 of the paper. -/
theorem lemma11_compl_re : REPred fun n => n ∉ Tset Rpi := by
  have h : Partrec fun n : ℕ => Nat.rfind fun x => (Part.some (Rpi n x) : Part Bool) :=
    Partrec.rfind primrec_Rpi.to_comp.partrec₂
  refine h.dom_re.of_eq fun n => ?_
  have h1 : (Nat.rfind fun x => (Part.some (Rpi n x) : Part Bool)).Dom ↔ ∃ x, Rpi n x = true :=
    Nat.rfind_dom.trans ⟨fun ⟨x, hx, _⟩ => ⟨x, (Part.mem_some_iff.1 hx).symm⟩,
      fun ⟨x, hx⟩ => ⟨x, Part.mem_some_iff.2 hx.symm, fun _ => trivial⟩⟩
  rw [h1]
  simp [Tset]

#print axioms Describability.lemma11_compl_re

/-- In the paper: Theorem 14, last paragraph, formats verifiable in the limit: f is hyperarithmetic
if and only if it has a certificate format whose hypothesis is effectively verifiable in the limit.

Label: known; see `thm14_iff`. -/
theorem thm14_iff_limit {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffLimitVerifiableN H := by
  constructor
  · intro hf
    obtain ⟨Φ, H, h, hH⟩ := thm14_converse hf
    exact ⟨Φ, H, h, RandomJudge.effLimit_of_effRefutable hH⟩
  · rintro ⟨Φ, H, h, hH⟩
    by_contra hf
    exact thm14b_special hf ⟨Φ, H, h, Or.inr hH⟩

#print axioms Describability.thm14_iff_limit

/-- In the paper: Theorem 14, last paragraph, Σ¹₁ formats: f is hyperarithmetic if and only if it has
a certificate format whose hypothesis is Σ¹₁ without parameters.

Label: known; see `thm14_iff`. -/
theorem thm14_iff_sigma11 {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ Sigma11Cl H := by
  constructor
  · intro hf
    obtain ⟨Φ, H, h, hH⟩ := thm14_converse hf
    exact ⟨Φ, H, h, sigma11Cl_of_refutable hH⟩
  · rintro ⟨Φ, H, h, hH⟩
    by_contra hf
    exact thm14b hf ⟨Φ, H, h, hH⟩

#print axioms Describability.thm14_iff_sigma11

namespace Interactive

/-- Auxiliary lemma: what some method surely verifies, some method verifies in the limit. -/
theorem limitVerifiableN_of_surely {α : Type*} {H : Set (ℕ → α)} (h : SurelyVerifiableN H) :
    LimitVerifiableN H := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun l => (List.range (l.length + 1)).any fun i => M (l.take i), fun y => ?_⟩
  have key : ∀ t, ((List.range ((prefN y t).length + 1)).any fun i => M ((prefN y t).take i)) = true
      ↔ ∃ n ≤ t, M (prefN y n) = true := by
    intro t
    simp only [List.any_eq_true, List.mem_range, length_prefN, Nat.lt_succ_iff]
    refine exists_congr fun n => and_congr_right fun hn => ?_
    rw [take_prefN y hn]
  simp only [key, hM]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun t ht => ⟨n, ht, hn⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨n, -, hn⟩ := hs s le_rfl
    exact ⟨n, hn⟩

#print axioms Describability.Interactive.limitVerifiableN_of_surely

/-- Auxiliary lemma: what some method surely refutes, some method verifies in the limit. -/
theorem limitVerifiableN_of_refutable {α : Type*} [Primcodable α] {H : Set (ℕ → α)}
    (h : SurelyVerifiableN Hᶜ) : LimitVerifiableN H := by
  obtain ⟨x, hx⟩ := (Oracle.refutable_iff_exists_oracle H).1 h
  exact (Oracle.limit_iff_exists_oracle H).2 ⟨x, Oracle.limitRel_of_refutableRel hx⟩

#print axioms Describability.Interactive.limitVerifiableN_of_refutable

/-- In the paper: the paragraph after Theorem 17, Theorem 14 for respondents with memory, formats
verifiable in the limit (`memory_thm14_iff` is the case of sure refutation).

Label: corollary of `memory_effLimit_iff` and `thm14_iff_limit`. -/
theorem memory_thm14_iff_limit {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (q : List (ℕ × ℕ) → ℕ) (M : List (ℕ × ℕ) → Bool)
      (Φ : List ℕ → ℕ → Option ℕ) (H : Set (List ℕ → ℕ)), Computable q ∧ Computable M ∧
        Computable₂ Φ ∧ H.Nonempty ∧ (∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (runM q σ t) = true) ∧
          ∀ σ ∈ H, ∀ n, Outputs Φ (answers q σ) n (f n) := by
  constructor
  · intro hf
    obtain ⟨Φ, A, ⟨hΦ, ⟨a, ha⟩, hv⟩, M, hM, hA⟩ := thm14_iff_limit.1 hf
    refine ⟨List.length, fun t => M (t.map Prod.snd), Φ, answers List.length ⁻¹' A,
      Computable.list_length, hM.comp computable_map_snd, hΦ, ⟨recite a, ?_⟩, fun σ => ?_,
      fun σ hσ n => hv _ hσ n⟩
    · rw [mem_preimage, answers_recite]; exact ha
    · simp only [map_snd_runM]; exact hA _
  · rintro ⟨q, M, Φ, H, hq, hM, hΦ, ⟨σ₀, hσ₀⟩, hH, hv⟩
    obtain ⟨A, hA, rfl⟩ := (memory_effLimit_iff hq H).1 ⟨M, hM, hH⟩
    refine thm14_iff_limit.2 ⟨Φ, A, ⟨hΦ, ⟨_, hσ₀⟩, fun a ha n => ?_⟩, hA⟩
    have := hv (recite a) (by rw [mem_preimage, answers_recite]; exact ha) n
    rwa [answers_recite] at this

#print axioms Describability.Interactive.memory_thm14_iff_limit

end Interactive

namespace Oracle

/-- In the paper: Proposition 18(e), with the behaviour named: y* of Proposition 13 is surely refuted
relative to every oracle x, although y* is not computable. (`baire_gap` says only that some such
behaviour exists.)

Label: known; Moschovakis (2009), 3E.16. -/
theorem baire_gap_yStar :
    (∀ x, EffSurelyRefutableRel x ({yNStar} : Set (ℕ → Bool × ℕ))) ∧ ¬ Computable yNStar :=
  ⟨fun x => refutableRel_of_eff x (prop13_singleton ▸ prop13_refutable),
    prop13_excludes yNStar yNStar_mem⟩

#print axioms Describability.Oracle.baire_gap_yStar

end Oracle

namespace Bell

open Interactive

variable {S Q : Type}

/-- In the paper: Theorem 19(c), first sentence, with its exact hypothesis: for every input some
local model wins every round if and only if every question is won by at least one table. The paper
states it for every game in which each table loses on some question; that alone is not enough (see
`local_wins_fails`).

Label: elementary. -/
theorem local_wins_iff {G : Game S Q} :
    (∀ z : ℕ → Q, ∃ A : List Q → S, WinsAll G A z) ↔ ∀ q, ∃ s, G.win s q = true := by
  constructor
  · intro h q
    obtain ⟨A, hA⟩ := h fun _ => q
    exact ⟨_, hA 0⟩
  · intro h z
    choose t ht using h
    exact ⟨fun l => t (z l.length), fun n => by simp only [length_prefN]; exact ht _⟩

#print axioms Describability.Bell.local_wins_iff

/-- In the paper: Theorem 19(c): the hypothesis of `local_wins_iff` cannot be dropped. There is a
game in which every table loses on some question, and an input on which no local model, and not even
a model that sees the whole question, wins every round: one of its two questions is never won.

Label: elementary. -/
theorem local_wins_fails : ∃ (G : Game Bool Bool) (z : ℕ → Bool), G.NoPerfect ∧
    (¬ ∃ A : List Bool → Bool, WinsAll G A z) ∧
      ¬ ∃ A : List Bool → Bool → Bool, ∀ n, G.win (A (prefN z n) (z n)) (z n) = true :=
  ⟨⟨fun _ q => q⟩, fun _ => false, fun _ => ⟨false, rfl⟩,
    fun ⟨_, h⟩ => Bool.false_ne_true (h 0), fun ⟨_, h⟩ => Bool.false_ne_true (h 0)⟩

#print axioms Describability.Bell.local_wins_fails

/-- In the paper: Theorem 19(d): the hypothesis "at least two questions" cannot be dropped. With a
single question the only input is unguessable, because every guess is right, and it is computable.

Label: elementary. -/
theorem unguessable_one_question (z : ℕ → Unit) : Unguessable z ∧ Computable z :=
  ⟨fun _ _ => ⟨0, rfl⟩, Computable.const ()⟩

#print axioms Describability.Bell.unguessable_one_question

/-- In the paper: Table 3, row "the input is unguessable", first two cells: with at least two
questions, no method surely verifies and no method surely refutes that an input is unguessable.

Label: corollary of `unguessable_not_limitVerifiable`. -/
theorem unguessable_not_surely [Primcodable Q] [Finite Q] (hQ : ∃ a b : Q, a ≠ b) :
    ¬ SurelyVerifiableN {z : ℕ → Q | Unguessable z} ∧
      ¬ SurelyVerifiableN {z : ℕ → Q | Unguessable z}ᶜ :=
  ⟨fun h => unguessable_not_limitVerifiable hQ (limitVerifiableN_of_surely h),
    fun h => unguessable_not_limitVerifiable hQ (limitVerifiableN_of_refutable h)⟩

#print axioms Describability.Bell.unguessable_not_surely

/-- In the paper: Table 3, row "the input is ν-stochastic", first two cells: if no question has
probability 1, no method surely verifies and no method surely refutes that an input is ν-stochastic.

Label: corollary of `stochastic_not_limitVerifiable`. -/
theorem stochastic_not_surely [Fintype Q] [Primcodable Q] [DecidableEq Q] {w : Q → ℝ}
    (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) (hlt : ∀ q, w q < 1) :
    ¬ SurelyVerifiableN {z : ℕ → Q | Stochastic w z} ∧
      ¬ SurelyVerifiableN {z : ℕ → Q | Stochastic w z}ᶜ :=
  ⟨fun h => stochastic_not_limitVerifiable h0 h1 hlt (limitVerifiableN_of_surely h),
    fun h => stochastic_not_limitVerifiable h0 h1 hlt (limitVerifiableN_of_refutable h)⟩

#print axioms Describability.Bell.stochastic_not_surely

/-- In the paper: Table 3, row "the upper limit of the winning rate is > c", first two cells: for
0 ≤ c < 1 it is neither surely verifiable nor surely refutable, provided a round can be won and can
be lost.

Label: corollary of `rateSup_not_limitVerifiable`. -/
theorem rateSup_not_surely {T : Type} [Primcodable T] {w : T → Bool} {t₁ t₀ : T}
    (h₁ : w t₁ = true) (h₀ : w t₀ = false) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ SurelyVerifiableN {y : ℕ → T | c < limsup (rate w y) atTop} ∧
      ¬ SurelyVerifiableN {y : ℕ → T | c < limsup (rate w y) atTop}ᶜ :=
  ⟨fun h => rateSup_not_limitVerifiable h₁ h₀ hc0 hc1 (limitVerifiableN_of_surely h),
    fun h => rateSup_not_limitVerifiable h₁ h₀ hc0 hc1 (limitVerifiableN_of_refutable h)⟩

#print axioms Describability.Bell.rateSup_not_surely

end Bell

namespace RandomJudge

/-- In the paper: Theorem 21(d), Corollary 10 in full for computable judges who use randomness: a
nonempty hypothesis that excludes machines and has fewer than continuum many elements is not
verifiable with any reliability p > 1/2 (`random_cor10_singleton` is the case of one element).

Label: corollary of `random_thm9`. -/
theorem random_cor10 {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) {H : Set Cantor} (hne : H.Nonempty)
    (hK : ExcludesMachines H) (hlt : Cardinal.mk H < Cardinal.continuum) : ¬ EffTwoSided p H :=
  fun h => hlt.ne (random_thm9 hp hp1 h hne hK)

#print axioms Describability.RandomJudge.random_cor10

end RandomJudge

end Describability
