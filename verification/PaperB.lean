import PaperA8

/-!
# Sentences of the final wording of Appendix B that the library proves only in parts

`blind-spec-feedback-4.md` quotes the final wording of B.3, B.15, B.18(c)–(d), B.21(d)–(e), B.22(d) and of
Appendix A.8. `differences.md` (6.7) lists sentence by sentence which theorem proves it; most of them are in the library.
This file contains the rest:

* Theorem 21(d): the library assumes p ≤ 1; the paper does not mention it, because it follows if the hypothesis is
  not empty.
* Theorem 21(e), “all this is also true of questioning judges”: the library has (a), (b), Theorem 9 and verification
  with probability 1 by a computable judge; here are the second sentence of (c), Corollary 10 and Theorem 14.
* Theorem 19, probabilistic version: “The condition of a common distribution cannot be dropped.” No specified
  statement and no theorem of the library says this.
* Theorem 22(d): “x′ ≥_T ∅″” with the jump of A.8, “the set of programs that halt given x”. `PaperA8.jump_equiv`
  compares this set with the jump of the library for one x; here is the same for the double jump, so for the whole
  sentence.
-/

open Set MeasureTheory
open scoped ENNReal
open Describability Describability.CantorSpace Describability.Interactive Describability.RandomJudge

namespace PaperB

variable {α : Type*}

/-- A judge that verifies a nonempty hypothesis with reliability p shows that p ≤ 1. -/
theorem le_one_of_effTwoSided [Primcodable α] {p : ℝ} {H : Set (ℕ → α)} (h : EffTwoSided p H)
    (hne : H.Nonempty) : p ≤ 1 := by
  obtain ⟨M, -, hM⟩ := h
  obtain ⟨y, hy⟩ := hne
  exact ((hM y).1 hy).trans MeasureTheory.measureReal_le_one

#print axioms PaperB.le_one_of_effTwoSided

/-! ## Theorem 21(d) -/

/-- “Let p > 1/2. If a computable judge using randomness verifies with reliability p a non-empty hypothesis H that
has no computable element, then H contains continuum many behaviours.” Label: `random_thm9` without p ≤ 1. -/
theorem b21d_first {p : ℝ} (hp : 1 / 2 < p) {H : Set Cantor} (hH : EffTwoSided p H) (hne : H.Nonempty)
    (hK : ExcludesMachines H) : Cardinal.mk H = Cardinal.continuum :=
  random_thm9 hp (le_one_of_effTwoSided hH hne) hH hne hK

#print axioms PaperB.b21d_first

/-- “Such a judge therefore verifies no hypothesis of this kind with fewer than continuum many elements.” Label:
`random_cor10` without p ≤ 1. -/
theorem b21d_second {p : ℝ} (hp : 1 / 2 < p) {H : Set Cantor} (hne : H.Nonempty)
    (hK : ExcludesMachines H) (hc : Cardinal.mk H < Cardinal.continuum) : ¬ EffTwoSided p H := fun h =>
  hc.ne (b21d_first hp h hne hK)

#print axioms PaperB.b21d_second

/-- “f has a witness format in which H can be verified in this way exactly if f is hyperarithmetical.” The number p
may depend on the format. Label: consequence of `random_thm14_iff`. -/
theorem b21d_third {f : ℕ → ℕ} : Hyperarithmetic f ↔
    ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)) (p : ℝ),
      1 / 2 < p ∧ CertFormat f Φ H ∧ EffTwoSided p H := by
  constructor
  · intro hf
    obtain ⟨Φ, H, h1, h2⟩ := (random_thm14_iff (p := 1) (by norm_num) le_rfl).1 hf
    exact ⟨Φ, H, 1, by norm_num, h1, h2⟩
  · rintro ⟨Φ, H, p, hp, h1, h2⟩
    exact (random_thm14_iff hp (le_one_of_effTwoSided h2 h1.2.1)).2 ⟨Φ, H, h1, h2⟩

#print axioms PaperB.b21d_third

/-! ## Theorem 21(e) -/

/-- “For every questioning judge that uses randomness there is a passive judge that settles on “yes” for exactly the
same sequences of tosses.” For computable judges: the passive judge is computable too. (For arbitrary judges this is
`exists_passive`.) Label: `effJudge_sim` and `settles_sim` in one statement. -/
theorem b21e_computable [Primcodable α] {q : Cantor → List (ℕ × α) → ℕ}
    {M : Cantor → List (ℕ × α) → Bool} (hq : UnifComputable q) (hM : UnifComputable M) :
    ∃ M' : Cantor → List α → Bool, EffJudge M' ∧ ∀ σ, Settles M' σ = IntSettles q M σ :=
  ⟨_, effJudge_sim hq hM, settles_sim q M⟩

#print axioms PaperB.b21e_computable

/-- The second sentence of Theorem 21(c) for questioning judges: a questioning judge using randomness with
P_ω = 1 exactly on H exists if and only if H is an intersection of countably many hypotheses verifiable in the limit.
Label: consequence of `almostSure_iff`. -/
theorem b21e_c [Countable α] (H : Set (ℕ → α)) :
    (∃ (q : Cantor → List (ℕ × α) → ℕ) (M : Cantor → List (ℕ × α) → Bool), MeasurableRule q ∧
      MeasurableJudge M ∧ ∀ σ, σ ∈ H ↔ (coin half).real (IntSettles q M σ) = 1) ↔
    ∃ A : ℕ → Set (ℕ → α), (∀ e, LimitVerifiableN (A e)) ∧ H = ⋂ e, A e := by
  rw [← almostSure_iff]
  constructor
  · rintro ⟨q, M, hq, hM, h⟩
    obtain ⟨M', hM', e⟩ := exists_passive hq hM
    exact ⟨M', hM', fun σ => by rw [e]; exact h σ⟩
  · rintro ⟨M, hM, h⟩
    obtain ⟨q, M', hq, hM', e⟩ := exists_interactive hM
    exact ⟨q, M', hq, hM', fun σ => by rw [e]; exact h σ⟩

#print axioms PaperB.b21e_c

/-- Corollary 10 for computable questioning judges using randomness. Label: consequence of `random_thm9`. -/
theorem b21e_cor10 {p : ℝ} (hp : 1 / 2 < p) {H : Set Cantor} (hne : H.Nonempty)
    (hK : ExcludesMachines H) (hc : Cardinal.mk H < Cardinal.continuum) :
    ¬ IntEffGapVerifiable (1 - p) p H := fun h =>
  b21d_second hp hne hK hc ((intEffGap_iff _ _ _).1 h)

#print axioms PaperB.b21e_cor10

/-- Theorem 14 for computable questioning judges using randomness, for respondents without memory. Label:
consequence of `random_thm14_iff`. -/
theorem b21e_thm14 {f : ℕ → ℕ} : Hyperarithmetic f ↔
    ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)) (p : ℝ),
      1 / 2 < p ∧ CertFormat f Φ H ∧ IntEffGapVerifiable (1 - p) p H := by
  simp only [intEffGap_iff]
  exact b21d_third

#print axioms PaperB.b21e_thm14

/-! ## Theorem 19, probabilistic version -/

/-- “If the probability of some question decreases fast enough from round to round, then with positive probability the
rule that always guesses this question never hits.” The questions are independent, with the law νs n in round n;
“fast enough” means here that the probabilities of the question q have a sum below 1. Label: elementary. -/
theorem b19_never_hits {Q : Type*} [MeasurableSpace Q] [MeasurableSingletonClass Q] (νs : ℕ → Measure Q)
    [∀ n, IsProbabilityMeasure (νs n)] (q : Q) (h : ∑' n, νs n {q} < 1) :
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

#print axioms PaperB.b19_never_hits

/-- “The condition of a common distribution cannot be dropped”: there are independent questions with positive
probabilities in every round that are not unguessable with probability 1. Label: elementary. -/
theorem b19_common_law_needed : ∃ (νs : ℕ → Measure Bool) (_ : ∀ n, IsProbabilityMeasure (νs n)),
    (∀ n b, νs n {b} ≠ 0) ∧ ¬ ∀ᵐ z ∂(Measure.infinitePi νs), Bell.Unguessable z := by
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

#print axioms PaperB.b19_common_law_needed

/-! ## Theorem 22(d), with the jump of Appendix A.8 -/

section Jump

open Describability.Oracle Describability.Hyper Describability.HighOracle

/-- What can be enumerated from y can be enumerated from x, if y is computable from x. -/
theorem sig_trans {γ : Type*} [Primcodable γ] {x y : ℕ → ℕ} (hy : RecFn x y) {P : γ → Prop}
    (h : Sig y P) : Sig x P := by
  obtain ⟨D, hD, hs⟩ := sig_iff.1 h
  have h1 : Sig x fun p : γ × List ℕ => D p.1 p.2 = true ∧ ∀ i < p.2.length, y i = p.2.getD i 0 :=
    (Sig.dec (q := fun p : γ × List ℕ => D p.1 p.2) hD).and
      (Sig.ball (P := fun q : (γ × List ℕ) × ℕ => y q.2 = q.1.2.getD q.2 0)
        (hy.sigEq Computable.snd ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
          Primrec.snd).to_comp) (Computable.list_length.comp Computable.snd))
  refine h1.exists.of_iff fun c => (hs c).trans ⟨fun ⟨L, hL⟩ => ⟨prefN y L, hL, fun i hi => ?_⟩, ?_⟩
  · rw [length_prefN] at hi
    simp [prefN, hi]
  · rintro ⟨σ, hσ, he⟩
    have : prefN y σ.length = σ := List.ext_getElem (length_prefN _ _) fun i h1 h2 => by
      simp [prefN, he i h2, h2]
    exact ⟨σ.length, by rw [this]; exact hσ⟩

#print axioms PaperB.sig_trans

/-- Computability from an oracle is transitive. -/
theorem recFn_trans {x y f : ℕ → ℕ} (hy : RecFn x y) (hf : RecFn y f) : RecFn x f :=
  recFn_iff_sig.2 (sig_trans hy (recFn_iff_sig.1 hf))

#print axioms PaperB.recFn_trans

open Classical in
/-- “x′ is the set of programs that halt given x” (Appendix A.8), as a sequence of zeros and ones. -/
noncomputable def jumpA8 (x : ℕ → ℕ) (e : ℕ) : ℕ := if e ∈ PaperA8.HaltSet x then 1 else 0

/-- The jump of A.8 and that of the library are computable from each other. -/
theorem jumpA8_equiv (x : ℕ → ℕ) : RecFn (jumpA8 x) (Jf x) ∧ RecFn (Jf x) (jumpA8 x) := by
  classical
  obtain ⟨⟨f, hf, h1⟩, ⟨g, hg, h2⟩⟩ := PaperA8.jump_equiv x
  constructor
  · have : Jf x = fun i => jumpA8 x (g i) := funext fun i => by
      simp only [Jf, jumpA8]; exact if_congr (h2 i) rfl rfl
    rw [this]
    exact RecFn.comp ((recFn_iff_recIn _ _).2 (recIn_self _)) hg
  · have : jumpA8 x = fun e => Jf x (f e) := funext fun e => by
      simp only [Jf, jumpA8]; exact if_congr (h1 e) rfl rfl
    rw [this]
    exact RecFn.comp ((recFn_iff_recIn _ _).2 (recIn_self _)) hf

#print axioms PaperB.jumpA8_equiv

/-- The jump preserves computability from an oracle. -/
theorem jump_mono {x y : ℕ → ℕ} (h : RecFn x y) : RecFn (Jf x) (Jf y) := by
  classical
  obtain ⟨g, hg, hs⟩ := Sig.toJump (sig_trans h (sig_jump y))
  have : Jf y = fun i => Jf x (g i) := funext fun i => by
    simp only [Jf]; exact if_congr (hs i) rfl rfl
  rw [this]
  exact RecFn.comp ((recFn_iff_recIn _ _).2 (recIn_self _)) hg

#print axioms PaperB.jump_mono

/-- “K is verifiable in the limit by a method computable from x exactly if x is high, that is, x′ ≥_T ∅″”, with the jump
of Appendix A.8. Label: `K_effLimitVerifiableRel_iff` with another form of the jump. -/
theorem b22d_first (x : ℕ → ℕ) : EffLimitVerifiableRel x CantorSpace.K ↔
    RecFn (jumpA8 x) (jumpA8 (jumpA8 fun _ => 0)) := by
  rw [K_effLimitVerifiableRel_iff]
  have h0 := jumpA8_equiv fun _ => 0
  constructor
  · intro h
    exact recFn_trans (jumpA8_equiv x).1 (recFn_trans (recFn_trans h (jump_mono h0.2))
      (jumpA8_equiv _).2)
  · intro h
    exact recFn_trans (jumpA8_equiv x).2 (recFn_trans (recFn_trans h (jumpA8_equiv _).1)
      (jump_mono h0.1))

#print axioms PaperB.b22d_first

/-- “The halting problem is an example”, with the jump of Appendix A.8. Label: consequence of `b22d_first`. -/
theorem b22d_second : EffLimitVerifiableRel (jumpA8 fun _ => 0) CantorSpace.K :=
  (b22d_first _).2 ((recFn_iff_recIn _ _).2 (recIn_self _))

#print axioms PaperB.b22d_second

end Jump

end PaperB
