import Bridge2b

/-!
# Computable rational values

`Challenge2b.lean` says of a computable law that the probabilities are given by a computable function
with values in ℚ. Mathlib's coding of ℚ counts, below the code of (numerator, denominator), the codes
that belong to a reduced fraction. Here it is proved that a quotient of two computable functions with
values in ℕ is computable in this coding.
-/

open Encodable

namespace Bridge2b

/-- The code of (numerator, denominator). -/
def pairCode (q : ℚ) : ℕ := Nat.pair (Equiv.intEquivNat q.num) q.den

/-- The codes of reduced fractions with positive denominator. -/
def IsReducedCode (m : ℕ) : Prop :=
  0 < m.unpair.2 ∧ Nat.gcd (Equiv.intEquivNat.symm m.unpair.1).natAbs m.unpair.2 = 1

instance : DecidablePred IsReducedCode := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The reduced codes are the codes of the rational numbers. -/
theorem isReducedCode_iff (m : ℕ) : IsReducedCode m ↔ m ∈ Set.range pairCode := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Equiv.intEquivNat.symm m.unpair.1, m.unpair.2, h1.ne', h2⟩, ?_⟩
    simp [pairCode]
  · rintro ⟨q, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [pairCode] using q.pos
    · simpa [pairCode] using q.reduced

#print axioms Bridge2b.isReducedCode_iff

/-- Mathlib's code of a rational number counts the reduced codes below its own. -/
theorem encode_rat (q : ℚ) : @encode ℚ (Primcodable.ofDenumerable ℚ).toEncodable q =
    (List.range (pairCode q)).countP (fun m => decide (IsReducedCode m)) := by
  have h : @encode ℚ (Primcodable.ofDenumerable ℚ).toEncodable q = @List.countP ℕ (fun m => @decide (m ∈ Set.range (@encode ℚ Rat.instEncodable))
      (@decidableRangeEncode ℚ Rat.instEncodable m)) (List.range (@encode ℚ Rat.instEncodable q)) := rfl
  refine h.trans (List.countP_congr fun m _ => ?_)
  exact (@decide_eq_true_iff _ (_)).trans ((isReducedCode_iff m).symm.trans decide_eq_true_iff.symm)

#print axioms Bridge2b.encode_rat

/-- The greatest common divisor by bounded search. -/
theorem gcd_eq_findGreatest (a b : ℕ) :
    Nat.findGreatest (fun k => a % k = 0 ∧ b % k = 0) (a + b) = Nat.gcd a b := by
  simp only [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_gcd_iff]
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h | h
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.1 h
    simp
  · have h1 : 1 ≤ a + b := by
      by_contra h0
      have : a = 0 ∧ b = 0 := by omega
      rw [this.1, this.2] at h
      exact absurd h (by decide)
    refine le_antisymm (Nat.le_of_dvd h ?_) (Nat.le_findGreatest ?_ dvd_rfl)
    · exact Nat.findGreatest_spec (P := fun k => k ∣ Nat.gcd a b) h1 (one_dvd _)
    · by_cases ha : a = 0
      · subst ha; simp
      · exact (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha)).trans (Nat.le_add_right a b)

#print axioms Bridge2b.gcd_eq_findGreatest

/-- The greatest common divisor is primitive recursive. -/
theorem primrec_gcd : Primrec₂ Nat.gcd := by
  have hp : PrimrecRel fun (p : ℕ × ℕ) (k : ℕ) => p.1 % k = 0 ∧ p.2 % k = 0 :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)).and
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0))
  exact (Primrec.nat_findGreatest (Primrec.nat_add.comp Primrec.fst Primrec.snd) hp).of_eq
    fun p => gcd_eq_findGreatest p.1 p.2

#print axioms Bridge2b.primrec_gcd

/-- The absolute value of an integer, read off from its code. -/
theorem natAbs_code (k : ℕ) : (Equiv.intEquivNat.symm k).natAbs = (k + 1) / 2 := by
  obtain ⟨z, rfl⟩ := Equiv.intEquivNat.surjective k
  rw [Equiv.symm_apply_apply]
  cases z with
  | ofNat n =>
    have : Equiv.intEquivNat (Int.ofNat n) = 2 * n := rfl
    rw [this, Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
  | negSucc n =>
    have : Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1 := rfl
    rw [this, Int.natAbs_negSucc]; omega

#print axioms Bridge2b.natAbs_code

/-- Being a reduced code is primitive recursive. -/
theorem primrec_isReducedCode : PrimrecPred IsReducedCode := by
  have h1 : Primrec fun m : ℕ => m.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun m : ℕ => m.unpair.2 := Primrec.snd.comp Primrec.unpair
  refine ((Primrec.nat_lt.comp (Primrec.const 0) h2).and
    (Primrec.eq.comp (primrec_gcd.comp (Primrec.nat_div.comp (Primrec.succ.comp h1)
      (Primrec.const 2)) h2) (Primrec.const 1))).of_eq fun m => ?_
  rw [IsReducedCode, natAbs_code]

#print axioms Bridge2b.primrec_isReducedCode

/-- A quotient of computable natural numbers is computable as a rational number. -/
theorem computable_div {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) (h0 : ∀ a, g a ≠ 0) : Computable fun a => (f a : ℚ) / (g a : ℚ) := by
  have hgcd : Computable fun a => Nat.gcd (f a) (g a) := primrec_gcd.to_comp.comp hf hg
  have hN : Computable fun a => 2 * (f a / Nat.gcd (f a) (g a)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.nat_div.to_comp.comp hf hgcd)
  have hD : Computable fun a => g a / Nat.gcd (f a) (g a) := Primrec.nat_div.to_comp.comp hg hgcd
  have hcode : ∀ a, pairCode ((f a : ℚ) / (g a : ℚ)) =
      Nat.pair (2 * (f a / Nat.gcd (f a) (g a))) (g a / Nat.gcd (f a) (g a)) := by
    intro a
    have hpos : 0 < Nat.gcd (f a) (g a) := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (h0 a))
    have hD0 : 0 < g a / Nat.gcd (f a) (g a) :=
      Nat.div_pos (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (h0 a))) hpos
    have hq : (f a : ℚ) / (g a : ℚ) =
        ((f a / Nat.gcd (f a) (g a) : ℕ) : ℤ) / ((g a / Nat.gcd (f a) (g a) : ℕ) : ℤ) := by
      rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left _ _) (by positivity),
        Nat.cast_div (Nat.gcd_dvd_right _ _) (by positivity)]
      field_simp
    have hc : Nat.Coprime (Int.natAbs ((f a / Nat.gcd (f a) (g a) : ℕ) : ℤ))
        (Int.natAbs ((g a / Nat.gcd (f a) (g a) : ℕ) : ℤ)) := by
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.coprime_div_gcd_div_gcd hpos
    have e1 := Rat.num_div_eq_of_coprime (by exact_mod_cast hD0) hc
    have e2 := Rat.den_div_eq_of_coprime (by exact_mod_cast hD0) hc
    rw [pairCode, hq, e1]
    rw [show ((_ : ℚ).den) = g a / Nat.gcd (f a) (g a) from by exact_mod_cast e2]
    rfl
  refine Computable.encode_iff.1 ?_
  have hc := Describability.CantorSpace.computable_list_countP
    (f := fun a => List.range (Nat.pair (2 * (f a / Nat.gcd (f a) (g a))) (g a / Nat.gcd (f a) (g a))))
    (p := fun _ m => decide (IsReducedCode m))
    (Primrec.list_range.to_comp.comp (Primrec₂.natPair.to_comp.comp hN hD))
    ((primrec_isReducedCode.decide.to_comp).comp Computable.snd)
  refine hc.of_eq fun a => ?_
  exact ((encode_rat _).trans (by rw [hcode])).symm

#print axioms Bridge2b.computable_div

end Bridge2b
