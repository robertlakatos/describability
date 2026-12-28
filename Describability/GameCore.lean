import Describability.GameDefs
import Describability.Reindexing
import Describability.Remarks
import Describability.Interactive
import Describability.BellStat
import Describability.Thm4bc

/-!
# The finite core of the game "Human or machine?": theorems

`GameDefs.lean` defines the finite computations of the 14 nights of the game, and the program
`gamecore` prints them into `game/game-core.json`. The theorems here say what the printed values mean
and connect them to the statements of the paper. They do not use the compiled program: the finite
checks are done by the kernel (`decide`). That the JSON file contains the values of these definitions also
depends on the Lean compiler.

All statements are elementary or instances of theorems proved elsewhere in this repository.
-/

open MeasureTheory ProbabilityTheory
open Describability.CantorSpace

namespace Describability.Game

/-! ## Nights 1 and 2: programs, the diagonal, judges -/

-- Auxiliary lemma for the finite core of the game (all nights); no separate counterpart in the
-- paper (formalization tool).
theorem pref_eq_word (ω : Cantor) (n : ℕ) : pref ω n = word ω n := by
  apply List.ext_getElem <;> simp [pref, word]

#print axioms Describability.Game.pref_eq_word

-- Auxiliary lemma for the finite core of the game (nights 1, 2 and 10); no separate counterpart
-- in the paper (formalization tool).
theorem progZero_mem_K : progZero ∈ K := Computable.const false

#print axioms Describability.Game.progZero_mem_K

-- Auxiliary lemma for the finite core of the game (nights 1, 2 and 10); no separate counterpart
-- in the paper (formalization tool).
theorem progOne_mem_K : progOne ∈ K := Computable.const true

#print axioms Describability.Game.progOne_mem_K

-- Auxiliary lemma for the finite core of the game (nights 1 and 2); no separate counterpart in
-- the paper (formalization tool).
theorem periodic_mem_K (f : ℕ → Bool) (m : ℕ)
    (hf : ∀ i, f i = f (i % m)) (hm : 0 < m) : f ∈ K := by
  have h : f = fun i => ((List.range m).map f).getD (i % m) false := by
    funext i
    rw [hf i]
    simp [List.getD_eq_getElem?_getD, Nat.mod_lt i hm]
  change Computable f
  rw [h]
  exact ((Primrec.list_getD false).comp (Primrec.const _)
    (Primrec.nat_mod.comp Primrec.id (Primrec.const m))).to_comp

#print axioms Describability.Game.periodic_mem_K

/-- Night 1 of the game: program 5 says 1 exactly at the square numbers. -/
theorem progSquare_iff (i : ℕ) : progSquare i = true ↔ IsSquare i := by
  simp only [progSquare, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, -, h⟩; exact ⟨k, h.symm⟩
  · rintro ⟨k, h⟩; exact ⟨k, by nlinarith [Nat.zero_le k], h.symm⟩

#print axioms Describability.Game.progSquare_iff

-- Auxiliary lemma for the finite core of the game (nights 1 and 2); no separate counterpart in
-- the paper (formalization tool).
theorem progSquare_mem_K : progSquare ∈ K := by
  have h : Primrec progSquare := by
    refine Primrec.list_any (f := fun i => List.range (i + 1)) (p := fun i k => decide (k * k = i))
      (Primrec.list_range.comp Primrec.succ) ?_
    exact (Primrec.eq.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd) Primrec.fst).decide
  exact h.to_comp

#print axioms Describability.Game.progSquare_mem_K

/-- Nights 1 and 2 of the game. In the paper: Section 2.3 and Figure 2. All six programs are
computable behaviours, that is, elements of K. -/
theorem programs_computable : ∀ p ∈ programs, p ∈ K := by
  simp only [programs, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact progZero_mem_K
  · exact progOne_mem_K
  · exact periodic_mem_K _ 2 (fun i => by simp [progAlt]) (by norm_num)
  · exact periodic_mem_K _ 3 (fun i => by simp [progThree]) (by norm_num)
  · exact progSquare_mem_K
  · exact periodic_mem_K _ 64 (fun i => by simp [progPiece]) (by norm_num)

#print axioms Describability.Game.programs_computable

-- Auxiliary lemma for the finite core of the game (night 1); no separate counterpart in the
-- paper (formalization tool).
theorem length_diagFrom (n : ℕ) (ps : List (ℕ → Bool)) : (diagFrom n ps).length = ps.length := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih => simp [diagFrom, ih]

#print axioms Describability.Game.length_diagFrom

-- Auxiliary lemma for the finite core of the game (night 1); no separate counterpart in the
-- paper (formalization tool).
theorem getD_diagFrom (n : ℕ) (ps : List (ℕ → Bool)) (i : ℕ) (hi : i < ps.length) :
    (diagFrom n ps).getD i false = !(ps[i] (n + i)) := by
  induction ps generalizing n i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [diagFrom]
    | succ i =>
      have hi' : i < ps.length := by simpa using hi
      have := ih (n + 1) i hi'
      simp only [diagFrom, List.getD_cons_succ, List.getElem_cons_succ, this,
        show n + 1 + i = n + (i + 1) by omega]

#print axioms Describability.Game.getD_diagFrom

/-- Night 1 of the game. In the paper: the diagonal step in the proof of Theorem 2, for a finite
list of programs. Every infinite sequence that begins with `start` and goes on with the signs of
`diagFrom` differs from every program on the list. Deviation: in the proof of Theorem 2 the demon
also waits for the verdict "machine" between two steps; that is not part of this finite statement.
-/
theorem diagonal_differs (start : List Bool) (ps : List (ℕ → Bool)) (ω : Cantor)
    (h : pref ω (start.length + ps.length) = start ++ diagFrom start.length ps) :
    ∀ p ∈ ps, ω ≠ p := by
  intro p hp he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have h1 := CantorSpace.getD_pref ω (show start.length + i < start.length + ps.length by omega)
  rw [h, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    getD_diagFrom _ _ _ hi, ← he] at h1
  cases hb : ω (start.length + i) <;> simp [hb] at h1

#print axioms Describability.Game.diagonal_differs

/-- Night 1 of the game: the four signs of the example, after the beginning 1011. -/
theorem diagExample_eq : diagExample = [true, false, true, true] := by decide

#print axioms Describability.Game.diagExample_eq

-- Auxiliary lemma for the finite core of the game (night 2); no separate counterpart in the
-- paper (formalization tool).
theorem primrec_lastSigns (k : ℕ) : Primrec (lastSigns k) :=
  Primrec.list_drop.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const k)) Primrec.id

#print axioms Describability.Game.primrec_lastSigns

-- Auxiliary lemma for the finite core of the game (night 2); no separate counterpart in the
-- paper (formalization tool).
theorem primrec_patient : Primrec patient := by
  refine Primrec.or.comp (Primrec.nat_lt.comp Primrec.list_length (Primrec.const 5)).decide ?_
  exact Primrec.list_any (p := fun _ b => b) (primrec_lastSigns 5) Primrec.snd

#print axioms Describability.Game.primrec_patient

-- Auxiliary lemma for the finite core of the game (night 2); no separate counterpart in the
-- paper (formalization tool).
theorem primrec_repeats : Primrec₂ repeats := by
  refine Primrec.list_all (f := fun q : List Bool × ℕ => List.range q.1.length)
    (p := fun q i => decide (i < q.2) || (q.1.getD i false == q.1.getD (i - q.2) false))
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) ?_
  refine Primrec.or.comp
    (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide ?_
  exact Primrec.beq.comp
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_sub.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

#print axioms Describability.Game.primrec_repeats

-- Auxiliary lemma for the finite core of the game (night 2); no separate counterpart in the
-- paper (formalization tool).
theorem primrec_patternSeeker : Primrec patternSeeker := by
  refine Primrec.or.comp (Primrec.nat_lt.comp (Primrec.list_length.comp (primrec_lastSigns 12))
    (Primrec.const 4)).decide (Primrec.not.comp ?_)
  exact Primrec.list_any (f := fun _ => List.range 6)
    (p := fun w j => repeats (lastSigns 12 w) (j + 1)) (Primrec.const _)
    (primrec_repeats.comp ((primrec_lastSigns 12).comp Primrec.fst) (Primrec.succ.comp Primrec.snd))

#print axioms Describability.Game.primrec_patternSeeker

-- Auxiliary lemma for the finite core of the game (night 2); no separate counterpart in the
-- paper (formalization tool).
theorem primrec_whimsical : Primrec whimsical :=
  Primrec.not.comp (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 7))
    (Primrec.const 0)).decide

#print axioms Describability.Game.primrec_whimsical

/-- Night 2 of the game. In the paper: Section 2.4 (methods). All three judges are computable. -/
theorem judges_computable : ∀ M ∈ judges, Computable M := by
  simp only [judges, List.mem_cons, List.not_mem_nil, or_false]
  rintro M (rfl | rfl | rfl)
  exacts [primrec_patient.to_comp, primrec_patternSeeker.to_comp, primrec_whimsical.to_comp]

#print axioms Describability.Game.judges_computable

/-- The judge M errs on ω in the sense of Theorem 2: "from some point on M always says not a
machine" is not equivalent to "ω is not computable". -/
def Errs (M : List Bool → Bool) (ω : Cantor) : Prop :=
  ¬ ((∃ N, ∀ n ≥ N, M (pref ω n) = true) ↔ ω ∉ K)

/-- Night 2 of the game. In the paper: Theorem 2 (`thm2`). Every judge, computable or not, errs on
some sequence; in particular each of the three judges of the game does. -/
theorem judge_errs (M : List Bool → Bool) : ∃ ω, Errs M ω := by
  by_contra h
  exact thm2 ⟨M, fun ω => by_contra fun hω => h ⟨ω, hω⟩⟩

#print axioms Describability.Game.judge_errs

-- Auxiliary lemma for the finite core of the game (night 2); no separate counterpart in the
-- paper (formalization tool).
theorem lastSigns_pref (ω : Cantor) {k n : ℕ} (h : k ≤ n) :
    lastSigns k (pref ω n) = word (fun j => ω (n - k + j)) k := by
  apply List.ext_getElem
  · simp [lastSigns, pref, word]; omega
  · intro i h1 h2
    simp [lastSigns, pref, word]

#print axioms Describability.Game.lastSigns_pref

/-- Night 2 of the game: a concrete error of the patient judge. The all-1 program is a machine,
but from the fifth sign on the judge always says "not a machine". -/
theorem patient_errs : Errs patient progOne := by
  intro h
  refine h.1 ⟨5, fun n hn => ?_⟩ progOne_mem_K
  rw [patient, lastSigns_pref _ hn]
  simp [progOne, word, List.range_succ]

#print axioms Describability.Game.patient_errs

/-- The sequence that repeats 0010111. -/
def sevenCycle : ℕ → Bool := fun i =>
  [false, false, true, false, true, true, true].getD (i % 7) false

/-- Night 2 of the game: a concrete error of the pattern-seeking judge. The sequence that repeats
0010111 is computable, but its period is longer than what the judge looks for. -/
theorem patternSeeker_errs : Errs patternSeeker sevenCycle := by
  intro h
  refine h.1 ⟨12, fun n hn => ?_⟩
    (periodic_mem_K _ 7 (fun i => by simp [sevenCycle]) (by norm_num))
  have h1 : (fun j => sevenCycle (n - 12 + j)) = fun j => sevenCycle ((n - 12) % 7 + j) := by
    funext j; simp [sevenCycle]
  have key : ∀ r < 7,
      patternSeeker (word (fun j => sevenCycle (r + j)) 12) = true := by decide
  have h2 := key ((n - 12) % 7) (Nat.mod_lt _ (by norm_num))
  rw [← h1] at h2
  rw [patternSeeker, lastSigns_pref _ hn]
  simpa [patternSeeker, lastSigns, word] using h2

#print axioms Describability.Game.patternSeeker_errs

/-- Night 2 of the game: the whimsical judge errs on every non-computable sequence, because it
says "machine" at every length divisible by 7. -/
theorem whimsical_errs {ω : Cantor} (hω : ω ∉ K) : Errs whimsical ω := by
  intro h
  obtain ⟨N, hN⟩ := h.2 hω
  have := hN (7 * N) (by omega)
  simp [whimsical, length_pref] at this

#print axioms Describability.Game.whimsical_errs

/-! ## Night 3: slow or stuck? -/

/-- Night 3 of the game. The night belongs to the hypothesis "the respondent is a machine", which
has no numbered statement in the paper (`K_limitVerifiable`, `K_not_effLimitVerifiable` in
`MachineSide.lean`). Here only its simplest reason: for every t there is a computable run that
agrees with a stuck run up to step t and prints something after it. The quantifiers cannot be
exchanged: a run that agrees with the stuck one for all t is the stuck one. -/
theorem slow_or_stuck (t : ℕ) : Computable (slowRun t) ∧ Computable stuckRun ∧
    (∀ s ≤ t, slowRun t s = stuckRun s) ∧ slowRun t (t + 1) ≠ stuckRun (t + 1) := by
  refine ⟨?_, Computable.const _, fun s hs => by simp [slowRun, stuckRun, hs],
    by simp [slowRun, stuckRun]⟩
  exact (Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const t)) (Primrec.const _)
    (Primrec.const _)).to_comp

#print axioms Describability.Game.slow_or_stuck

/-! ## Night 4: telling two coins apart -/

/-- The bias a/d as a point of the unit interval. -/
noncomputable def bias (a d : ℕ) (h : a ≤ d) : unitInterval :=
  ⟨(a : ℝ) / d, by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem ber_real (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p {b}).toReal = if b then (p : ℝ) else 1 - p := by
  cases b
  · rw [bernoulliMeasure_apply_singleton_right p (by decide)]; simp [unitInterval.toNNReal]; rfl
  · rw [bernoulliMeasure_apply_singleton_left p (by decide)]; simp [unitInterval.toNNReal]; rfl

#print axioms Describability.Game.ber_real

/-- The probability of a word under the coin with bias p: p to the number of 1s times 1 − p to the
number of 0s. Used for night 4 of the game. -/
theorem coin_cyl_real (p : unitInterval) (s : List Bool) :
    (coin p).real (cyl s) = (p : ℝ) ^ s.count true * (1 - p) ^ s.count false := by
  rw [Measure.real, cyl_eq_pi, coin, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  simp only [ber_real]
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    cases b <;> simp [pow_succ] <;> ring

#print axioms Describability.Game.coin_cyl_real

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem sum_words (f : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ CantorSpace.W n, f (s.count true) (s.count false) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (n.choose ij.1 : ℝ) * f ij.1 ij.2 := by
  rw [CantorSpace.W, List.sum_toFinset _ (nodup_allLists n)]
  induction n generalizing f with
  | zero => simp [allLists]
  | succ n ih =>
    have h : ((allLists (n + 1)).map fun s => f (s.count true) (s.count false)).sum =
        ((allLists n).map fun s => f (s.count true) (s.count false + 1)).sum +
          ((allLists n).map fun s => f (s.count true + 1) (s.count false)).sum := by
      rw [allLists]
      induction allLists n with
      | nil => simp
      | cons s l ihl =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ihl]
        simp; ring
    rw [h, ih fun i j => f i (j + 1), ih fun i j => f (i + 1) j,
      Finset.sum_antidiagonal_choose_succ_mul]
    congr 1
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]

#print axioms Describability.Game.sum_words

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem gap_cast (x y : ℕ) : ((gap x y : ℕ) : ℝ) = |(x : ℝ) - y| := by
  unfold gap
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (by simpa using h)]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]

#print axioms Describability.Game.gap_cast

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem coinSum_eq (P D a d n fuel k : ℕ) :
    coinSum P D a d n fuel k (n.choose k) = ∑ j ∈ Finset.range fuel, n.choose (k + j) *
      gap (P ^ (k + j) * (D - P) ^ (n - (k + j)) * d ^ n)
        (a ^ (k + j) * (d - a) ^ (n - (k + j)) * D ^ n) := by
  induction fuel generalizing k with
  | zero => simp [coinSum]
  | succ fuel ih =>
    have hc : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    rw [coinSum, hc, ih, Finset.sum_range_succ', add_comm]
    simp only [add_zero, Nat.add_comm, Nat.add_left_comm]

#print axioms Describability.Game.coinSum_eq

/-- Night 4 of the game. In the paper: Section 3.6, the distance in Theorem 6. For rational biases
the finite integer computation of the game is exactly the total variation distance `dTV` of the
first n tosses. -/
theorem coin_dTV {P D a d : ℕ} (hP : P ≤ D) (ha : a ≤ d) (hD : 0 < D) (hd : 0 < d) (n : ℕ) :
    dTV (coin (bias P D hP)) (coin (bias a d ha)) n = (coinNum P D a d n : ℝ) / coinDen D d n := by
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h0 := coinSum_eq P D a d n (n + 1) 0
  rw [Nat.choose_zero_right] at h0
  rw [dTV]
  simp only [coin_cyl_real]
  rw [sum_words fun i j =>
      |((bias P D hP : unitInterval) : ℝ) ^ i * (1 - (bias P D hP : unitInterval)) ^ j -
      ((bias a d ha : unitInterval) : ℝ) ^ i * (1 - (bias a d ha : unitInterval)) ^ j|,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coinNum, h0, coinDen]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have e1 : (1 : ℝ) - P / D = (D - P) / D := by field_simp
  have e2 : (1 : ℝ) - a / d = (d - a) / d := by field_simp
  have e3 : (D : ℝ) ^ n = D ^ k * D ^ (n - k) := by rw [← pow_add]; congr 1; omega
  have e4 : (d : ℝ) ^ n = d ^ k * d ^ (n - k) := by rw [← pow_add]; congr 1; omega
  simp only [zero_add, gap_cast, bias]
  push_cast [Nat.cast_sub hP, Nat.cast_sub ha]
  have key : ((P : ℝ) / D) ^ k * (1 - P / D) ^ (n - k) - (a / d) ^ k * (1 - a / d) ^ (n - k) =
      (P ^ k * (D - P) ^ (n - k) * d ^ n - a ^ k * (d - a) ^ (n - k) * D ^ n) / (D * d) ^ n := by
    rw [e1, e2, mul_pow, div_pow, div_pow, div_pow, div_pow, e3, e4]
    field_simp
  rw [key, abs_div, abs_of_pos (show (0 : ℝ) < (D * d) ^ n by positivity)]
  field_simp

#print axioms Describability.Game.coin_dTV

/-- The distance of two coin laws does not decrease with the number of tosses. (Used to exclude
denominators in night 4 of the game; elementary.) -/
theorem dTV_coin_mono (p q : unitInterval) {m n : ℕ} (h : m ≤ n) :
    dTV (coin p) (coin q) m ≤ dTV (coin p) (coin q) n := by
  refine monotone_nat_of_le_succ (f := dTV (coin p) (coin q)) (fun n => ?_) h
  simp only [dTV, CantorSpace.W]
  rw [List.sum_toFinset _ (nodup_allLists n), List.sum_toFinset _ (nodup_allLists (n + 1))]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [allLists]
  induction allLists n with
  | nil => simp
  | cons s l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero]
    refine add_le_add ?_ ih
    have e : (coin p).real (cyl s) - (coin q).real (cyl s) =
        ((coin p).real (cyl (false :: s)) - (coin q).real (cyl (false :: s))) +
          ((coin p).real (cyl (true :: s)) - (coin q).real (cyl (true :: s))) := by
      simp only [coin_cyl_real]
      simp only [List.count_cons_self, List.count_cons, beq_iff_eq, Bool.false_eq_true,
        Bool.true_eq_false, ite_false, add_zero, pow_succ]
      ring
    rw [e]
    exact abs_add_le _ _

#print axioms Describability.Game.dTV_coin_mono

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem coinClose_iff {P D a d : ℕ} (hP : P ≤ D) (ha : a ≤ d) (hD : 0 < D) (hd : 0 < d) (n : ℕ) :
    coinClose P D n d a = true ↔ dTV (coin (bias P D hP)) (coin (bias a d ha)) n ≤ 1 / 20 := by
  have h2 : 0 < coinDen D d n := by unfold coinDen; positivity
  rw [coin_dTV hP ha hD hd, coinClose, decide_eq_true_eq, div_le_div_iff₀ (by exact_mod_cast h2)
    (by norm_num), one_mul, mul_comm (20 : ℕ)]
  exact_mod_cast Iff.rfl

#print axioms Describability.Game.coinClose_iff

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem not_close_of_le {P D a d m n : ℕ} (hP : P ≤ D) (ha : a ≤ d) (hD : 0 < D) (hd : 0 < d)
    (hmn : m ≤ n) (h : coinClose P D m d a = false) : coinClose P D n d a = false := by
  by_contra hc
  rw [Bool.not_eq_false, coinClose_iff hP ha hD hd] at hc
  have := (coinClose_iff hP ha hD hd m).2 ((dTV_coin_mono _ _ hmn).trans hc)
  rw [h] at this; cases this

#print axioms Describability.Game.not_close_of_le

/-- Night 4 of the game: the numerator found is the least one with this denominator for which the
deviation is at most 1/20. -/
theorem coinNumerator_spec {P D n d a : ℕ} (hP : P ≤ D) (hD : 0 < D) (hd : 0 < d)
    (h : coinNumerator P D n d = some a) :
    IsLeast {a | ∃ ha : a ≤ d, dTV (coin (bias P D hP)) (coin (bias a d ha)) n ≤ 1 / 20} a := by
  rw [coinNumerator, List.find?_range_eq_some] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : a ≤ d := by simpa [Nat.lt_succ_iff] using h2
  refine ⟨⟨ha, (coinClose_iff hP ha hD hd n).1 h1⟩, ?_⟩
  rintro b ⟨hb, hb'⟩
  by_contra hlt
  have := h3 b (by omega)
  rw [(coinClose_iff hP hb hD hd n).2 hb'] at this
  cases this

#print axioms Describability.Game.coinNumerator_spec

/-- Night 4 of the game. In the paper: Theorem 6, for coins and ε = 1/20. The denominator found is
the least one for which some coin with this denominator is at distance at most 1/20 on n tosses.
-/
theorem coinDenominator_spec {P D n d : ℕ} (hP : P ≤ D) (hD : 0 < D)
    (h : coinDenominator P D n = some d) :
    IsLeast {d | 0 < d ∧ ∃ a, ∃ ha : a ≤ d,
      dTV (coin (bias P D hP)) (coin (bias a d ha)) n ≤ 1 / 20} d := by
  rw [coinDenominator, List.find?_map, Option.map_eq_some_iff] at h
  obtain ⟨e, h, rfl⟩ := h
  rw [List.find?_range_eq_some] at h
  obtain ⟨h1, -, h3⟩ := h
  constructor
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1
    exact ⟨Nat.succ_pos e, a, (coinNumerator_spec hP hD (Nat.succ_pos e) ha).1⟩
  · rintro c ⟨hc, a, ha, hac⟩
    by_contra hlt
    have h4 := h3 (c - 1) (by omega)
    have hc1 : c - 1 + 1 = c := by omega
    simp only [Function.comp, hc1, Bool.not_eq_true', Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none, coinNumerator, List.find?_eq_none] at h4
    exact h4 a (by simpa [Nat.lt_succ_iff] using ha) ((coinClose_iff hP ha hD hc n).2 hac)

#print axioms Describability.Game.coinDenominator_spec

/-- A cheap certificate that a/d is not close at n tosses: it is not close already for some m ≤ n
on the list. Used only in proofs. -/
def farBy (P D n : ℕ) (ms : List ℕ) (d a : ℕ) : Bool :=
  ms.any fun m => decide (m ≤ n) && !coinClose P D m d a

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem not_close_of_farBy {P D n d a : ℕ} {ms : List ℕ} (hP : P ≤ D) (ha : a ≤ d) (hD : 0 < D)
    (hd : 0 < d) (h : farBy P D n ms d a = true) : coinClose P D n d a = false := by
  simp only [farBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨m, -, hm, h⟩ := h
  exact not_close_of_le hP ha hD hd hm h

#print axioms Describability.Game.not_close_of_farBy

-- Auxiliary lemma for the finite core of the game (night 4); no separate counterpart in the
-- paper (formalization tool).
theorem coin_search {P D n d a : ℕ} (ms : List ℕ) (hP : P ≤ D) (hD : 0 < D) (hd : d < 200)
    (had : a ≤ d + 1)
    (hc : coinClose P D n (d + 1) a = true)
    (h1 : ((List.range d).all fun e => (List.range (e + 2)).all fun b =>
      farBy P D n ms (e + 1) b) = true)
    (h2 : ((List.range a).all fun b => farBy P D n ms (d + 1) b) = true) :
    coinDenominator P D n = some (d + 1) ∧ coinNumerator P D n (d + 1) = some a := by
  have hn : coinNumerator P D n (d + 1) = some a := by
    rw [coinNumerator, List.find?_range_eq_some]
    refine ⟨hc, by simp; omega, fun b hb => ?_⟩
    rw [not_close_of_farBy hP (by omega) hD (Nat.succ_pos d)
      (List.all_eq_true.1 h2 b (List.mem_range.2 hb))]
    rfl
  refine ⟨?_, hn⟩
  rw [coinDenominator, List.find?_map, Option.map_eq_some_iff]
  refine ⟨d, ?_, rfl⟩
  rw [List.find?_range_eq_some]
  refine ⟨by simp [hn], by simpa using hd, fun e he => ?_⟩
  simp only [Function.comp, Bool.not_eq_true', Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, coinNumerator, List.find?_eq_none]
  intro b hb
  have hb' : b < e + 2 := List.mem_range.1 hb
  rw [not_close_of_farBy hP (by omega) hD (Nat.succ_pos e)
    (List.all_eq_true.1 (List.all_eq_true.1 h1 e (List.mem_range.2 he)) b (List.mem_range.2 hb'))]
  simp

#print axioms Describability.Game.coin_search

/-- Night 4 of the game, first case (20 tosses): 4/13. -/
theorem coin_case1 : coinDenominator 314159265358979 coinScale 20 = some 13 ∧
    coinNumerator 314159265358979 coinScale 20 13 = some 4 :=
  coin_search [2, 5, 10, 20] (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms Describability.Game.coin_case1

/-- Night 4 of the game, second case (100 tosses): 5/12. -/
theorem coin_case2 : coinDenominator 414213562373095 coinScale 100 = some 12 ∧
    coinNumerator 414213562373095 coinScale 100 12 = some 5 :=
  coin_search [2, 5, 12, 25, 50, 100] (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms Describability.Game.coin_case2

/-- Night 4 of the game, third case (400 tosses): 18/25. -/
theorem coin_case3 : coinDenominator 718281828459045 coinScale 400 = some 25 ∧
    coinNumerator 718281828459045 coinScale 400 25 = some 18 :=
  coin_search [2, 5, 12, 25, 50, 100, 200, 300, 400] (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms Describability.Game.coin_case3

/-- Night 4 of the game: the printed fraction in lowest terms is the distance. -/
theorem coinDeviation_eq {P D a d : ℕ} (hP : P ≤ D) (ha : a ≤ d) (hD : 0 < D) (hd : 0 < d)
    (n : ℕ) :
    dTV (coin (bias P D hP)) (coin (bias a d ha)) n =
      ((coinDeviation P D a d n).1 : ℝ) / (coinDeviation P D a d n).2 := by
  have h2 : 0 < coinDen D d n := by unfold coinDen; positivity
  have hg : ((Nat.gcd (coinNum P D a d n) (coinDen D d n) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right _ h2).ne'
  rw [coin_dTV hP ha hD hd, coinDeviation, Nat.cast_div (Nat.gcd_dvd_left _ _) hg,
    Nat.cast_div (Nat.gcd_dvd_right _ _) hg, div_div_div_cancel_right₀ hg]

#print axioms Describability.Game.coinDeviation_eq

/-! ## Night 5: hitting a given sequence -/

/-- Night 5 of the game. In the paper: the example after Theorem 4 ("the probability that the
first n answers agree is 2⁻ⁿ"). A fair coin hits the first n signs of the target with probability
1/2ⁿ (`coin_half_cyl`). -/
theorem coinSeries_odds (n : ℕ) :
    coin half (cyl (word coinTarget n)) = (coinOdds n : ENNReal)⁻¹ := by
  rw [coin_half_cyl]
  simp [word, coinOdds, ENNReal.inv_pow]

#print axioms Describability.Game.coinSeries_odds

/-! ## Night 6: the tree -/

-- Auxiliary lemma for the finite core of the game (nights 2 and 6); no separate counterpart in
-- the paper (formalization tool).
theorem mem_words {n : ℕ} {s : List Bool} : s ∈ words n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t, ht, rfl | rfl⟩ <;> simp [ih.1 ht]
    · intro h
      rcases List.eq_nil_or_concat s with rfl | ⟨t, b, rfl⟩
      · simp at h
      · refine ⟨t, ih.2 (by simpa using h), ?_⟩
        cases b <;> simp

#print axioms Describability.Game.mem_words

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem subsets_eq (k : ℕ) (l : List (List Bool)) : subsets k l = List.sublistsLen k l := by
  induction l generalizing k with
  | nil => cases k <;> simp [subsets]
  | cons x l ih => cases k <;> simp [subsets, ih]

#print axioms Describability.Game.subsets_eq

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem survives_iff (S : List (List Bool)) (v : List Bool) :
    survives S v = true ↔ ∃ w ∈ S, v <+: w := by
  simp [survives]

#print axioms Describability.Game.survives_iff

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem branchesSoon_iff (S : List (List Bool)) (v : List Bool) :
    branchesSoon S v = true ↔ ∃ e e', e ≠ e' ∧ e.length = 2 ∧ e'.length = 2 ∧
      survives S (v ++ e) = true ∧ survives S (v ++ e') = true := by
  have hw : words 2 = [[false, false], [false, true], [true, false], [true, true]] := by decide
  rw [branchesSoon, decide_eq_true_eq, hw]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have H : ∀ a b c d a' b' : Bool, (a, b) ≠ (a', b') → survives S (v ++ [a, b]) = true →
        survives S (v ++ [a', b']) ≠ true := fun a b _ _ a' b' hne h1 =>
      hc _ _ (by simpa using hne) rfl rfl h1
    cases h1 : survives S (v ++ [false, false]) <;> cases h2 : survives S (v ++ [false, true]) <;>
      cases h3 : survives S (v ++ [true, false]) <;> cases h4 : survives S (v ++ [true, true]) <;>
      simp_all
  · rintro ⟨e, e', hne, he, he', h1, h2⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 he
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.1 he'
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [List.countP_cons] <;> omega

#print axioms Describability.Game.branchesSoon_iff

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem treeOk_iff (S : List (List Bool)) :
    treeOk S = true ↔ S ≠ [] ∧ ∀ v : List Bool, v.length ≤ 3 → survives S v = true →
      branchesSoon S v = true := by
  simp only [treeOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, mem_words]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun v hv hs => ?_⟩
    rcases h v.length (by omega) v rfl with h1 | h1
    · rw [hs] at h1; cases h1
    · exact h1
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun n hn v hv => ?_⟩
    cases hs : survives S v
    · exact Or.inl rfl
    · exact Or.inr (h v (by omega) hs)

#print axioms Describability.Game.treeOk_iff

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem four_le_above {S : List (List Bool)} (h5 : ∀ w ∈ S, w.length = 5)
    (h : treeOk S = true) {v : List Bool} (hl : v.length = 1) (hv : survives S v = true) :
    4 ≤ (S.toFinset.filter (v <+: ·)).card := by
  obtain ⟨-, h⟩ := (treeOk_iff S).1 h
  obtain ⟨e, e', hne, he, he', h1, h2⟩ := (branchesSoon_iff _ _).1 (h _ (by omega) hv)
  obtain ⟨f, f', hne1, hf, hf', h3, h4⟩ :=
    (branchesSoon_iff _ _).1 (h _ (by simp [hl, he]) h1)
  obtain ⟨g, g', hne2, hg, hg', h5', h6⟩ :=
    (branchesSoon_iff _ _).1 (h _ (by simp [hl, he']) h2)
  have full : ∀ u : List Bool, u.length = 5 → survives S u = true → u ∈ S := by
    intro u hu hs
    obtain ⟨x, hx, hp⟩ := (survives_iff _ _).1 hs
    rwa [hp.eq_of_length (by rw [hu, h5 x hx])]
  have hee : ∀ a b : List Bool, v ++ e ++ a ≠ v ++ e' ++ b := by
    intro a b hab
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at hab
    exact hne (List.append_inj_left hab (by rw [he, he']))
  have hsub : ({v ++ e ++ f, v ++ e ++ f', v ++ e' ++ g, v ++ e' ++ g'} : Finset (List Bool)) ⊆
      S.toFinset.filter (v <+: ·) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, List.mem_toFinset]
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine ⟨full _ ?_ ‹_›, by simp [List.append_assoc]⟩ <;>
      simp only [List.length_append, hl, he, he', hf, hf', hg, hg']
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · simpa using hne2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hee _ _, hee _ _⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using hne1, hee _ _, hee _ _⟩

#print axioms Describability.Game.four_le_above

/-- Night 6 of the game. In the paper: the counting step in the proof of Theorem 9 (Figure 3,
right: 2, 4, 8, …), cut off at length 5. A non-empty set of words of length 5 in which every
surviving node of length at most 3 branches within two levels has at least 4 elements. -/
theorem four_le_of_treeOk {S : List (List Bool)} (h5 : ∀ w ∈ S, w.length = 5)
    (h : treeOk S = true) : 4 ≤ S.toFinset.card := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil S ((treeOk_iff S).1 h).1
  exact (four_le_above h5 h (v := w.take 1) (by simp [h5 w hw])
    ((survives_iff _ _).2 ⟨w, hw, List.take_prefix _ _⟩)).trans
    (Finset.card_le_card (Finset.filter_subset _ _))

#print axioms Describability.Game.four_le_of_treeOk

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem same_start {S : List (List Bool)} (h5 : ∀ w ∈ S, w.length = 5) (h4 : S.length = 4)
    (h : treeOk S = true) : ∃ b : Bool, ∀ w ∈ S, [b] <+: w := by
  by_contra hc
  push Not at hc
  have hs : ∀ b : Bool, survives S [b] = true := by
    intro b
    obtain ⟨w, hw, hn⟩ := hc (!b)
    refine (survives_iff _ _).2 ⟨w, hw, ?_⟩
    obtain ⟨c, t, rfl⟩ : ∃ c t, w = c :: t := List.exists_cons_of_length_eq_add_one (h5 w hw)
    cases b <;> cases c <;> simp_all
  have hd : Disjoint (S.toFinset.filter ([false] <+: ·)) (S.toFinset.filter ([true] <+: ·)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨_, rfl⟩ := (Finset.mem_filter.1 h1).2
    simpa using (Finset.mem_filter.1 h2).2
  have h8 := Finset.card_union_of_disjoint hd
  have hle := (Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset ([false] <+: ·) S.toFinset)
    (Finset.filter_subset ([true] <+: ·) S.toFinset))).trans S.toFinset_card_le
  have := four_le_above h5 h (v := [false]) rfl (hs _)
  have := four_le_above h5 h (v := [true]) rfl (hs _)
  omega

#print axioms Describability.Game.same_start

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem nodup_words5 : (words 5).Nodup := by decide +kernel

#print axioms Describability.Game.nodup_words5

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem treeCount_eq_card (k : ℕ) : treeCount k =
    (((List.sublistsLen k (words 5)).filter treeOk).toFinset).card := by
  rw [treeCount, subsets_eq, List.countP_eq_length_filter, List.toFinset_card_of_nodup]
  exact (List.nodup_sublistsLen k nodup_words5).filter _

#print axioms Describability.Game.treeCount_eq_card

/-- Night 6 of the game: there are 128 good sets with 4 elements. -/
theorem treeCount_four : treeCount 4 = 128 := by
  have hw : ∀ S : List (List Bool), S.Sublist (words 5) → ∀ w ∈ S, w.length = 5 :=
    fun S hS w h => mem_words.1 (hS.subset h)
  let G : Bool → Finset (List (List Bool)) := fun b =>
    ((List.sublistsLen 4 ((words 5).filter ([b].isPrefixOf ·))).filter treeOk).toFinset
  have hG : ∀ b, (G b).card = 64 := by
    intro b
    rw [List.toFinset_card_of_nodup
      ((List.nodup_sublistsLen 4 (nodup_words5.filter _)).filter _), ← subsets_eq]
    revert b
    decide +kernel
  have hU : ((List.sublistsLen 4 (words 5)).filter treeOk).toFinset = G false ∪ G true := by
    ext S
    simp only [G, Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_sublistsLen]
    constructor
    · rintro ⟨⟨hs, hl⟩, hok⟩
      obtain ⟨b, hb⟩ := same_start (hw S hs) hl hok
      have : S.Sublist ((words 5).filter ([b].isPrefixOf ·)) := by
        have h1 := hs.filter ([b].isPrefixOf ·)
        rwa [List.filter_eq_self.2 (fun w h => by simpa using hb w h)] at h1
      cases b
      · exact Or.inl ⟨⟨this, hl⟩, hok⟩
      · exact Or.inr ⟨⟨this, hl⟩, hok⟩
    · rintro (⟨⟨hs, hl⟩, hok⟩ | ⟨⟨hs, hl⟩, hok⟩) <;>
        exact ⟨⟨hs.trans List.filter_sublist, hl⟩, hok⟩
  have hd : Disjoint (G false) (G true) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [G, List.mem_toFinset, List.mem_filter, List.mem_sublistsLen] at h1 h2
    obtain ⟨w, hwS⟩ := List.exists_mem_of_ne_nil S (by rintro rfl; simp at h1)
    have e1 := (List.mem_filter.1 (h1.1.1.subset hwS)).2
    have e2 := (List.mem_filter.1 (h2.1.1.subset hwS)).2
    cases w with
    | nil => simp at e1
    | cons c t => cases c <;> simp at e1 e2
  rw [treeCount_eq_card, hU, Finset.card_union_of_disjoint hd, hG, hG]

#print axioms Describability.Game.treeCount_four

-- Auxiliary lemma for the finite core of the game (night 6); no separate counterpart in the
-- paper (formalization tool).
theorem treeCount_small {k : ℕ} (hk : k < 4) : treeCount k = 0 := by
  rw [treeCount_eq_card, Finset.card_eq_zero, List.toFinset_eq_empty_iff, List.filter_eq_nil_iff]
  intro S hS hok
  obtain ⟨hs, hl⟩ := List.mem_sublistsLen.1 hS
  have := four_le_of_treeOk (fun w h => mem_words.1 (hs.subset h)) hok
  have := S.toFinset_card_le
  omega

#print axioms Describability.Game.treeCount_small

/-- Night 6 of the game: the smallest size of a good set is 4. -/
theorem treeMin_eq : treeMin = some 4 := by
  rw [treeMin, List.find?_range_eq_some]
  refine ⟨by simp [treeCount_four], by simp, fun j hj => by simp [treeCount_small hj]⟩

#print axioms Describability.Game.treeMin_eq

open Classical in
/-- Night 6 of the game: `treeCount k` is the number of the k-element sets of words of length 5
that are non-empty and in which every surviving node of length at most 3 has two different
surviving extensions two levels higher (that is, it branches within two levels). -/
theorem treeCount_eq (k : ℕ) : treeCount k = (((CantorSpace.W 5).powersetCard k).filter fun F =>
    F.Nonempty ∧ ∀ v : List Bool, v.length ≤ 3 → (∃ w ∈ F, v <+: w) →
      ∃ e e', e ≠ e' ∧ e.length = 2 ∧ e'.length = 2 ∧
        (∃ w ∈ F, v ++ e <+: w) ∧ ∃ w ∈ F, v ++ e' <+: w).card := by
  have hok : ∀ S : List (List Bool), treeOk S = true ↔ S.toFinset.Nonempty ∧
      ∀ v : List Bool, v.length ≤ 3 → (∃ w ∈ S.toFinset, v <+: w) →
      ∃ e e', e ≠ e' ∧ e.length = 2 ∧ e'.length = 2 ∧
        (∃ w ∈ S.toFinset, v ++ e <+: w) ∧ ∃ w ∈ S.toFinset, v ++ e' <+: w := by
    intro S
    rw [treeOk_iff, List.toFinset_nonempty_iff]
    simp only [branchesSoon_iff, survives_iff, List.mem_toFinset]
  rw [treeCount_eq_card]
  refine Finset.card_bij (fun S _ => S.toFinset) ?_ ?_ ?_
  · intro S hS
    simp only [List.mem_toFinset, List.mem_filter, List.mem_sublistsLen] at hS
    obtain ⟨⟨hs, hl⟩, h⟩ := hS
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun w hw => mem_W.2 (mem_words.1 (hs.subset (List.mem_toFinset.1 hw))), ?_⟩,
      (hok S).1 h⟩
    rw [List.toFinset_card_of_nodup (nodup_words5.sublist hs), hl]
  · intro S hS T hT hST
    simp only [List.mem_toFinset, List.mem_filter, List.mem_sublistsLen] at hS hT
    have key : ∀ S : List (List Bool), S.Sublist (words 5) →
        S = (words 5).filter (fun w => decide (w ∈ S.toFinset)) := by
      intro S hs
      have h1 := hs.filter (· ∈ S.toFinset)
      rw [List.filter_eq_self.2 (fun w h => by simpa using h)] at h1
      refine h1.eq_of_length (List.Perm.length_eq ?_)
      refine (List.perm_ext_iff_of_nodup (nodup_words5.sublist hs) (nodup_words5.filter _)).2 ?_
      intro w
      simpa using fun h => hs.subset h
    rw [key S hS.1.1, key T hT.1.1]
    rw [show S.toFinset = T.toFinset from hST]
  · intro F hF
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hF
    have hFe : ((words 5).filter (· ∈ F)).toFinset = F := by
      ext w
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_words]
      exact ⟨fun h => h.2, fun h => ⟨mem_W.1 (hF.1.1 h), h⟩⟩
    refine ⟨(words 5).filter (· ∈ F), ?_, hFe⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_sublistsLen]
    refine ⟨⟨List.filter_sublist, ?_⟩, ?_⟩
    · rw [← List.toFinset_card_of_nodup (nodup_words5.filter _), hFe, hF.1.2]
    · exact (hok _).2 (by rw [hFe]; exact hF.2)

#print axioms Describability.Game.treeCount_eq

/-! ## Night 7: small programs -/

-- Auxiliary lemma for the finite core of the game (night 7); no separate counterpart in the
-- paper (formalization tool).
theorem smallRun_eq (m fuel x top s : ℕ) (hx : x ≤ top) (r : ℕ × ℕ) :
    smallRun m fuel x top s = some r ↔ ∃ j ≤ fuel, (smallStep m)^[j] x = 1 ∧
      (∀ i < j, (smallStep m)^[i] x ≠ 1) ∧
      r = (max top ((Finset.range (j + 1)).sup fun i => (smallStep m)^[i] x), s + j) := by
  induction fuel generalizing x top s with
  | zero =>
    by_cases h : x = 1
    · simp [smallRun, h, eq_comm, show 1 ≤ top by omega]
    · simp [smallRun, h]
  | succ fuel ih =>
    by_cases h : x = 1
    · rw [smallRun, ite_eq_left h, Option.some_inj]
      constructor
      · rintro rfl; exact ⟨0, by omega, h, by simp, by simp [hx]⟩
      · rintro ⟨j, -, -, h2, rfl⟩
        obtain rfl : j = 0 := by
          by_contra hj; exact h2 0 (by omega) h
        simp [hx]
    · rw [smallRun, ite_eq_right h, ih _ _ _ (le_max_right _ _)]
      have e : ∀ j, max (max top (smallStep m x))
          ((Finset.range (j + 1)).sup fun i => (smallStep m)^[i] (smallStep m x)) =
          max top ((Finset.range (j + 1 + 1)).sup fun i => (smallStep m)^[i] x) := by
        intro j
        apply le_antisymm
        · refine max_le (max_le (le_max_left _ _) ?_) (Finset.sup_le fun i hi => ?_)
          · exact le_max_of_le_right
              (Finset.le_sup (f := fun i => (smallStep m)^[i] x) (b := 1) (by simp))
          · exact le_max_of_le_right (Finset.le_sup (f := fun i => (smallStep m)^[i] x)
              (b := i + 1) (by simpa using hi))
        · refine max_le (by simp) (Finset.sup_le fun i hi => ?_)
          cases i with
          | zero => exact le_max_of_le_left (le_max_of_le_left hx)
          | succ i =>
            exact le_max_of_le_right (Finset.le_sup
              (f := fun i => (smallStep m)^[i] (smallStep m x)) (by simpa using hi))
      constructor
      · rintro ⟨j, hj, h1, h2, rfl⟩
        refine ⟨j + 1, by omega, h1, ?_, by rw [e]; congr 1; omega⟩
        rintro (_ | i) hi
        · exact h
        · exact h2 i (by omega)
      · rintro ⟨_ | j, hj, h1, h2, rfl⟩
        · exact absurd h1 h
        · exact ⟨j, by omega, h1, fun i hi => h2 (i + 1) (by omega), by rw [e]; congr 1; omega⟩

#print axioms Describability.Game.smallRun_eq

/-- Night 7 of the game. The value `some (top, s)` of `small` means: s is the first step at which
the program is at 1, s ≤ 2000, and top is the largest number reached until then. -/
theorem small_eq_some (x m : ℕ) (r : ℕ × ℕ) : small x m = some r ↔
    r.2 ≤ smallFuel ∧ (smallStep m)^[r.2] x = 1 ∧ (∀ i < r.2, (smallStep m)^[i] x ≠ 1) ∧
      r.1 = (Finset.range (r.2 + 1)).sup fun i => (smallStep m)^[i] x := by
  have hm : ∀ j, max x ((Finset.range (j + 1)).sup fun i => (smallStep m)^[i] x) =
      (Finset.range (j + 1)).sup fun i => (smallStep m)^[i] x := fun j =>
    max_eq_right (Finset.le_sup (f := fun i => (smallStep m)^[i] x) (b := 0) (by simp))
  rw [small, smallRun_eq _ _ _ _ _ le_rfl]
  constructor
  · rintro ⟨j, h0, h1, h2, rfl⟩
    simp only [hm, zero_add]
    exact ⟨h0, h1, h2, trivial⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨r.2, h0, h1, h2, by rw [hm, ← h3, zero_add]⟩

#print axioms Describability.Game.small_eq_some

/-- Night 7 of the game. In the paper: Section 3.3 (the search for a short program with a given
output). The value `none` of `small` means only that the program does not halt within 2000 steps.
-/
theorem small_eq_none (x m : ℕ) : small x m = none ↔
    ∀ j ≤ smallFuel, (smallStep m)^[j] x ≠ 1 := by
  constructor
  · intro h j hj h1
    classical
    have hex : ∃ j, (smallStep m)^[j] x = 1 := ⟨j, h1⟩
    have := (small_eq_some x m ((Finset.range (Nat.find hex + 1)).sup fun i =>
      (smallStep m)^[i] x, Nat.find hex)).2 ⟨(Nat.find_min' hex h1).trans hj,
      Nat.find_spec hex, fun i hi => Nat.find_min hex hi, rfl⟩
    rw [h] at this; cases this
  · intro h
    cases hs : small x m with
    | none => rfl
    | some r =>
      obtain ⟨h0, h1, -⟩ := (small_eq_some x m r).1 hs
      exact absurd h1 (h _ h0)

#print axioms Describability.Game.small_eq_none

/-- Night 7 of the game: (largest number, number of steps) for the eight programs. The sixth
program does not halt within 2000 steps; nothing more is claimed about it. -/
theorem small_values : smallPrograms.map (fun p => small p.1 p.2) =
    [some (16, 7), some (16, 8), some (52, 16), some (52, 19), some (52, 14), none,
      some (16, 9), some (9232, 111)] := by decide +kernel

#print axioms Describability.Game.small_values

/-- Night 7 of the game: the outputs of the seven programs that halt. -/
theorem small_outputs : smallPrograms.map (fun p => (small p.1 p.2).map smallOutput) =
    [some [true, true, false, false, true, false, true, true],
      some [true, true, false, true, true, false, false, false],
      some [false, false, true, true, true, true, false, false],
      some [false, true, true, false, false, false, true, true],
      some [false, false, true, false, false, false, true, false],
      none,
      some [true, true, true, false, false, true, false, true],
      some [false, false, false, true, false, false, true, true]] := by decide +kernel

#print axioms Describability.Game.small_outputs

/-! ## Night 8: tickets -/

/-- Night 8 of the game. In the paper: Section 4.8 (Theorem 21) and Appendix B.10 ("attention is
necessarily spread thin"). However 16 tickets are divided among N programs, some program gets at
most 16 / N (rounded down). -/
theorem ticket_bound {N : ℕ} (t : Fin N → ℕ) (hN : 0 < N) (ht : ∑ i, t i = ticketTotal) :
    ∃ i, t i ≤ ticketShare N := by
  by_contra h
  push Not at h
  have : ∑ _i : Fin N, (ticketShare N + 1) ≤ ∑ i, t i := Finset.sum_le_sum fun i _ => h i
  rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ticketShare] at this
  exact absurd (Nat.lt_mul_div_succ ticketTotal hN) (by omega)

#print axioms Describability.Game.ticket_bound

/-- Night 8 of the game: `ticketShare N` is the largest possible value of the smallest share. -/
theorem ticket_greatest {N : ℕ} (hN : 0 < N) :
    IsGreatest {m | ∃ t : Fin N → ℕ, ∑ i, t i = ticketTotal ∧ ∀ i, m ≤ t i} (ticketShare N) := by
  constructor
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    refine ⟨fun i => ticketShare (M + 1) + if i = 0 then ticketTotal % (M + 1) else 0, ?_,
      fun i => Nat.le_add_right _ _⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ticketShare]
    exact Nat.div_add_mod _ _
  · rintro m ⟨t, ht, hm⟩
    obtain ⟨i, hi⟩ := ticket_bound t hN ht
    exact (hm i).trans hi

#print axioms Describability.Game.ticket_greatest

/-! ## Night 9: numbers -/

/-- Night 9 of the game, first question: 64 = 8² = 4³, and it is the least number above 1 that is
a square and a cube. In the paper: Section 4.4 (certificates that can be checked). -/
theorem witness_square_cube : squareAndCube = some 64 ∧ rootOf 2 64 = some 8 ∧
    rootOf 3 64 = some 4 ∧ 64 = 8 ^ 2 ∧ 64 = 4 ^ 3 := by decide +kernel

#print axioms Describability.Game.witness_square_cube

/-- Night 9 of the game, second question: 91 = 7 · 13. -/
theorem witness_factor : leastDivisor toFactor = some 7 ∧ toFactor = 7 * 13 := by decide +kernel

#print axioms Describability.Game.witness_factor

/-- Night 9 of the game, third question: a square never leaves remainder 2 when divided by 3. The
table of the three cases n = 0, 1, 2 contains all remainders. -/
theorem witness_residue (n : ℕ) : n ^ 2 % 3 ∈ squareResidues ∧ n ^ 2 % 3 ≠ 2 := by
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [pow_two, Nat.mul_mod, h, squareResidues, List.range_succ]

#print axioms Describability.Game.witness_residue

/-- Night 9 of the game, fourth question. In the paper: Section 4.3, a Π₁ sentence is refuted by
one counterexample. n² + n + 41 is prime for every n < 40, but not for n = 40, where 41 is a
divisor. -/
theorem witness_prime : (∀ n < 40, (primeFormula n).Prime) ∧ ¬ (primeFormula 40).Prime ∧
    primeFailure = some 40 ∧ leastDivisor (primeFormula 40) = some 41 := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro n hn
    interval_cases n <;> norm_num [primeFormula]
  · norm_num [primeFormula]

#print axioms Describability.Game.witness_prime

/-! ## Night 10: promises -/

-- Auxiliary lemma for the finite core of the game (night 10); no separate counterpart in the
-- paper (formalization tool).
theorem T_nonempty : (Tset Rpi).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine lemma11a ⟨fun n => .isFalse (h ▸ Set.notMem_empty n), ?_⟩
  exact (Computable.const false).of_eq fun n => rfl

#print axioms Describability.Game.T_nonempty

-- Auxiliary lemma for the finite core of the game (night 10); no separate counterpart in the
-- paper (formalization tool).
theorem T_ne_univ : ∃ n, n ∉ Tset Rpi := by
  by_contra h
  push Not at h
  refine lemma11a ⟨fun n => .isTrue (h n), ?_⟩
  exact (Computable.const true).of_eq fun n => rfl

#print axioms Describability.Game.T_ne_univ

-- Auxiliary lemma for the finite core of the game (night 10); no separate counterpart in the
-- paper (formalization tool).
theorem zero_mem_H1 (R : ℕ → ℕ → Bool) : progZero ∈ H1 R := fun n hn => by simp [progZero] at hn

#print axioms Describability.Game.zero_mem_H1

-- Auxiliary lemma for the finite core of the game (night 10); no separate counterpart in the
-- paper (formalization tool).
theorem one_mem_H2 (R : ℕ → ℕ → Bool) : progOne ∈ H2 R := fun _ _ => rfl

#print axioms Describability.Game.one_mem_H2

-- Auxiliary lemma for the finite core of the game (night 10); no separate counterpart in the
-- paper (formalization tool).
theorem zero_notMem_H2 : progZero ∉ H2 Rpi := by
  obtain ⟨n, hn⟩ := T_nonempty
  intro h
  simpa [progZero] using h n hn

#print axioms Describability.Game.zero_notMem_H2

-- Auxiliary lemma for the finite core of the game (night 10); no separate counterpart in the
-- paper (formalization tool).
theorem one_notMem_H1 : progOne ∉ H1 Rpi := by
  obtain ⟨n, hn⟩ := T_ne_univ
  exact fun h => hn (h n rfl)

#print axioms Describability.Game.one_notMem_H1

/-- Night 10 of the game. In the paper: Proposition 12 (H1–H4). All eight values of the table
`promises` are correct: the all-0 respondent keeps H1 and breaks H2, H3, H4, the all-1 respondent
keeps H2 and breaks H1, H3, H4. H1–H3 refer to the enumeration `Rpi` of the Π₁ sentences, H4 to
any enumeration of the sentences as in the paper (`SentEnum.H4P`). -/
theorem promises_correct (S : SentEnum) :
    ∀ ω v, (ω, v) ∈ promiseRespondents.zip promises →
      (v.getD 0 false = true ↔ ω ∈ H1 Rpi) ∧ (v.getD 1 false = true ↔ ω ∈ H2 Rpi) ∧
      (v.getD 2 false = true ↔ ω ∈ H3 Rpi) ∧ (v.getD 3 false = true ↔ ω ∈ S.H4P) := by
  have h3 : ∀ ω ∈ K, ω ∉ H3 Rpi := fun ω hK h => by
    rw [H3, Set.mem_singleton_iff] at h
    exact chiT_not_computable Rpi lemma11a (h ▸ hK)
  have h4 : ∀ ω ∈ K, ω ∉ S.H4P := fun ω hK h => S.H4P_excludes ω h hK
  intro ω v h
  simp only [promiseRespondents, promises, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [zero_mem_H1, zero_notMem_H2, h3 _ progZero_mem_K, h4 _ progZero_mem_K]
  · simp [one_mem_H2, one_notMem_H1, h3 _ progOne_mem_K, h4 _ progOne_mem_K]

#print axioms Describability.Game.promises_correct

/-- Night 10 of the game: the same for H4 in the representation of `Prop12H4.lean`. -/
theorem promises_H4 : progZero ∉ H4 ∧ progOne ∉ H4 :=
  ⟨fun h => H4_excludes _ h progZero_mem_K, fun h => H4_excludes _ h progOne_mem_K⟩

#print axioms Describability.Game.promises_H4

/-! ## Night 11: a forgetful respondent -/

/-- Night 11 of the game. In the paper: Theorem 16 (memoryless respondent). The set of
question–answer pairs does not depend on the order of the questions. -/
theorem transcript_order (r : ℕ → Bool) {o o' : List ℕ} (h : o.Perm o') :
    (transcript r o).toFinset = (transcript r o').toFinset := by
  ext p
  simp only [transcript, List.mem_toFinset, List.mem_map, h.mem_iff]

#print axioms Describability.Game.transcript_order

/-- Night 11 of the game. In the paper: Section 4.5. The transcript is the run of the interactive
judge that asks the questions in the given order (`Interactive.run`). -/
theorem transcript_eq_run (r : ℕ → Bool) (o : List ℕ) :
    transcript r o = Interactive.run (fun t => o.getD t.length 0) r o.length := by
  have key : ∀ n ≤ o.length, Interactive.run (fun t => o.getD t.length 0) r n =
      transcript r (o.take n) := by
    intro n hn
    induction n with
    | zero => simp [Interactive.run, transcript]
    | succ n ih =>
      have hl : (transcript r (o.take n)).length = n := by simp [transcript]; omega
      rw [Interactive.run, ih (by omega), hl, List.take_add_one]
      simp only [transcript, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show n < o.length by omega), Option.getD_some, List.map_append,
        Option.toList_some, List.map_cons, List.map_nil]
  rw [key _ le_rfl, List.take_length]

#print axioms Describability.Game.transcript_eq_run

/-- Night 11 of the game: the order in the example contains each of the questions 1, …, 8 once. -/
theorem ask_example : askOrder.Perm [1, 2, 3, 4, 5, 6, 7, 8] := by decide

#print axioms Describability.Game.ask_example

/-! ## Night 12: the book -/

/-- Night 12 of the game. In the paper: the diagonal step in the proof of Theorem 2, which holds
for a judge with any oracle too (Section 4.6; `Oracle.thm2_every_oracle`). The diagonal row of a
book is not in the book, for any number of rows of any length. -/
theorem bookDiagonal_notMem (book : List (List Bool)) : bookDiagonal book ∉ book := by
  intro h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have h1 : (bookDiagonal book).getD i false = !(book.getD i []).getD i false := by
    simp [bookDiagonal, List.getD_eq_getElem?_getD, hi]
  rw [List.getD_eq_getElem _ _ hi, he] at h1
  cases (bookDiagonal book).getD i false <;> simp at h1

#print axioms Describability.Game.bookDiagonal_notMem

-- Auxiliary lemma for the finite core of the game (night 12); no separate counterpart in the
-- paper (formalization tool).
theorem length_bookDiagonal (book : List (List Bool)) :
    (bookDiagonal book).length = book.length := by simp [bookDiagonal]

#print axioms Describability.Game.length_bookDiagonal

/-- Night 12 of the game: the diagonal row of the example is 01111. -/
theorem bookExample_eq : bookDiagonal bookExample = [false, true, true, true, true] := by decide

#print axioms Describability.Game.bookExample_eq

/-! ## Nights 13 and 14: two rooms -/

/-- Night 13 of the game. In the paper: Section 4.7. The rule of the game is the CHSH game of
`Bell.lean`. -/
theorem chshWin_eq (s : Strategy) (q : Bool × Bool) : chshWin s q = Bell.chsh.win s q := rfl

#print axioms Describability.Game.chshWin_eq

-- Auxiliary lemma for the finite core of the game (night 13); no separate counterpart in the
-- paper (formalization tool).
theorem mem_strategies (s : Strategy) : s ∈ strategies := by revert s; decide

#print axioms Describability.Game.mem_strategies

-- Auxiliary lemma for the finite core of the game (night 13); no separate counterpart in the
-- paper (formalization tool).
theorem strategies_nodup : strategies.Nodup ∧ strategies.length = 16 := by decide

#print axioms Describability.Game.strategies_nodup

-- Auxiliary lemma for the finite core of the game (night 13); no separate counterpart in the
-- paper (formalization tool).
theorem chsh_weight (s : Strategy) :
    Bell.weight Bell.unif4 (Bell.chsh.win s) = chshCount s / 4 := by
  simp only [Bell.weight, Bell.unif4, chshCount, questions, List.countP_cons, List.countP_nil,
    Fintype.sum_prod_type, Fintype.sum_bool, chshWin_eq]
  rcases Bool.eq_false_or_eq_true (Bell.chsh.win s (true, true)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (Bell.chsh.win s (true, false)) with h2 | h2 <;>
    rcases Bool.eq_false_or_eq_true (Bell.chsh.win s (false, true)) with h3 | h3 <;>
    rcases Bool.eq_false_or_eq_true (Bell.chsh.win s (false, false)) with h4 | h4 <;>
    norm_num [h1, h2, h3, h4]

#print axioms Describability.Game.chsh_weight

/-- Night 13 of the game: the best pair of answer lists wins on 3 of the 4 pairs of questions. -/
theorem chsh_max : IsGreatest (Set.range chshCount) 3 := by
  constructor
  · exact ⟨((false, false), (false, false)), by decide⟩
  · rintro _ ⟨s, rfl⟩; revert s; decide

#print axioms Describability.Game.chsh_max

/-- Night 13 of the game. In the paper: Section 4.7, the classical value 3/4 (`chsh_value`). The
value is the largest number of won pairs of questions, divided by 4. -/
theorem chsh_value_eq (m : ℕ) (hm : IsGreatest (Set.range chshCount) m) :
    Bell.value Bell.chsh Bell.unif4 = m / 4 := by
  rw [Bell.chsh_value, hm.unique chsh_max]; norm_num

#print axioms Describability.Game.chsh_value_eq

/-- Night 14 of the game. In the paper: Theorem 19 (`chsh_critical`). For every pair of questions
the pair of answer lists that the program finds loses there and wins on the other three. -/
theorem chshLoser_spec (q : Bool × Bool) : ∃ s, chshLoser q = some s ∧
    Bell.chsh.win s q = false ∧ ∀ q', q' ≠ q → Bell.chsh.win s q' = true := by
  revert q; decide

#print axioms Describability.Game.chshLoser_spec

end Describability.Game
