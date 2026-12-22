import Mathlib

/-!
# Theorem 3: Chaitin's information-theoretic incompleteness theorem

Programs: Mathlib's `Nat.Partrec.Code` type (codes of partial recursive functions).
The program `c` prints `x` if it halts on input 0 and returns `x` (`x : ℕ` is a finite data
sequence, e.g. the code of an initial segment `ω↾n`).

Deviations from the paper:
* The "length" of a program is measured by the index of its code (`Encodable.encode c`), not by
  its bit length; so `KC(x)` is the least code number whose program prints `x`. The statement of
  the theorem (there is a bound `c_F`) does not change, but the paper's `2·log₂ m + d_F` estimate
  does not appear, because the proof uses the recursion theorem (Kleene's fixed point theorem,
  Mathlib: `fixed_point₂`) instead of the length estimate of the program family `P_m`.
* Of the formal system we use only as much as the proof needs: its theorems of the form
  "KC(x) > m" can be enumerated computably, and they are true. The paper's further condition (it
  contains elementary arithmetic) ensures in the paper that F can express the statements
  "KC(x) > m" at all; here this is abstracted by the model: F enumerates these statements
  directly as pairs (x, m). So the condition is not dropped but built into the model.
-/

open Nat.Partrec Encodable

namespace Describability.Chaitin

/-- The program `c` prints `x` (on input 0). -/
def Outputs (c : Code) (x : ℕ) : Prop := c.eval 0 = Part.some x

/-- Kolmogorov complexity, measured by code number: the least `n` that is the code of a program
printing `x`. -/
noncomputable def KC (x : ℕ) : ℕ := sInf {n | ∃ c : Code, encode c = n ∧ Outputs c x}

-- Auxiliary lemma for Theorem 3 (Chaitin); no separate counterpart in the paper (formalization tool).
theorem KC_le {c : Code} {x : ℕ} (h : Outputs c x) : KC x ≤ encode c :=
  Nat.sInf_le ⟨c, rfl, h⟩

#print axioms Describability.Chaitin.KC_le

/-- The theorems of a formal system of the form "KC(x) > m": the `k`-th theorem is `some (x, m)`
if it is of the form "KC(x) > m", otherwise `none`. The enumeration is computable, the theorems
are true. -/
structure FormalSystem where
  thm : ℕ → Option (ℕ × ℕ)
  computable : Computable thm
  sound : ∀ k x m, thm k = some (x, m) → m < KC x

/-- `F` proves the statement "KC(x) > m". -/
def FormalSystem.Proves (F : FormalSystem) (x m : ℕ) : Prop := ∃ k, F.thm k = some (x, m)

/-- One step of the search: whether the `k`-th theorem is of the form "KC(x) > m" with
`m ≥ encode c`; if so, `x`. -/
def search (F : FormalSystem) (c : Code) (k : ℕ) : Option ℕ :=
  (F.thm k).bind fun p => cond (decide (encode c ≤ p.2)) (some p.1) none

-- Auxiliary lemma for Theorem 3 (Chaitin); no separate counterpart in the paper (formalization tool).
theorem computable₂_search (F : FormalSystem) : Computable₂ (search F) := by
  have hcond : Computable₂ fun (a : Code × ℕ) (p : ℕ × ℕ) =>
      cond (decide (encode a.1 ≤ p.2)) (some p.1) none :=
    (Computable.cond
      ((Primrec.nat_le.decide.to_comp).comp
        (Computable.encode.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.snd))
      (Computable.option_some.comp (Computable.fst.comp Computable.snd))
      (Computable.const none)).to₂
  exact Computable.option_bind (F.computable.comp Computable.snd) hcond

#print axioms Describability.Chaitin.computable₂_search

-- Auxiliary lemma for Theorem 3 (Chaitin); no separate counterpart in the paper (formalization tool).
theorem search_spec {F : FormalSystem} {c : Code} {k x : ℕ} (h : search F c k = some x) :
    ∃ m, encode c ≤ m ∧ F.thm k = some (x, m) := by
  unfold search at h
  cases hk : F.thm k with
  | none => rw [hk] at h; simp at h
  | some p =>
    rw [hk] at h
    obtain ⟨a, b⟩ := p
    by_cases hb : encode c ≤ b
    · simp only [Option.bind_some, hb, decide_true, Bool.cond_true, Option.some.injEq] at h
      exact ⟨b, hb, by rw [h]⟩
    · simp [hb] at h

#print axioms Describability.Chaitin.search_spec

/-- In the paper: Theorem 3 (Chaitin, 1974, applied), in a slightly stronger form. For every
(computably enumerable, sound) formal system `F` there is a constant `c_F` such that `F` proves
the statement "KC(x) > m" for no concrete `x` and no `m ≥ c_F` (in particular, not
"KC(x) > c_F" either).

Proof: by the recursion theorem there is a program `c` that, on input 0, searches among the
theorems of `F` for the first one of the form "KC(x) > m" with `m ≥ encode c`, and prints that
`x`. If `F` proved such a statement, `c` would print some `x′`, so `KC(x′) ≤ encode c ≤ m`,
contradicting the soundness of `F`. -/
theorem thm3 (F : FormalSystem) : ∃ cF : ℕ, ∀ x m, cF ≤ m → ¬ F.Proves x m := by
  have hf : Partrec₂ fun (c : Code) (_ : ℕ) => Nat.rfindOpt (search F c) :=
    Partrec.rfindOpt ((computable₂_search F).comp (Computable.fst.comp Computable.fst)
      Computable.snd)
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hf
  refine ⟨encode c, fun x m hm ⟨k, hk⟩ => ?_⟩
  have hsk : search F c k = some x := by simp [search, hk, hm]
  have hdom : (Nat.rfindOpt (search F c)).Dom := Nat.rfindOpt_dom.2 ⟨k, x, hsk⟩
  set x' := (Nat.rfindOpt (search F c)).get hdom
  have hmem : x' ∈ Nat.rfindOpt (search F c) := Part.get_mem hdom
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec hmem
  obtain ⟨m', hm', hk''⟩ := search_spec (Option.mem_def.1 hk')
  have hsound := lt_of_le_of_lt hm' (F.sound k' x' m' hk'')
  have hout : Outputs c x' := by
    unfold Outputs
    rw [hc]
    exact Part.eq_some_iff.2 hmem
  exact absurd (KC_le hout) (not_le.2 hsound)

#print axioms Describability.Chaitin.thm3

/-- The second sentence of Theorem 3: for no observed data sequence `ω↾n` (a list of bits,
identified with its code) does `F` prove that producing it requires a program with code number
greater than `c_F`. -/
theorem thm3_data (F : FormalSystem) :
    ∃ cF : ℕ, ∀ l : List Bool, ¬ F.Proves (encode l) cF := by
  obtain ⟨cF, h⟩ := thm3 F
  exact ⟨cF, fun l => h (encode l) cF le_rfl⟩

#print axioms Describability.Chaitin.thm3_data

/-! ## Program length in bits

The paper measures KC(x) as "the length of the shortest program" in bits. Here we state this as
well: the bit length of a program is the binary length (`Nat.size`) of its code number. Since
`Nat.size` is monotone, KC_bit(x) = size(KC(x)) (`KCbit_eq_size`), and Theorem 3 holds for this
measure too (`thm3_bits`). -/

/-- Kolmogorov complexity in bits: the length of the shortest (in binary length) program printing
x. -/
noncomputable def KCbit (x : ℕ) : ℕ := sInf {n | ∃ c : Code, Nat.size (encode c) = n ∧ Outputs c x}

-- Auxiliary lemma for Theorem 3 (Chaitin); no separate counterpart in the paper (formalization tool).
theorem outputs_const (x : ℕ) : Outputs (Code.const x) x := by
  simp [Outputs, Code.eval_const]

#print axioms Describability.Chaitin.outputs_const

-- Auxiliary lemma for Theorem 3 (Chaitin); no separate counterpart in the paper (formalization tool).
theorem KC_spec (x : ℕ) : ∃ c : Code, encode c = KC x ∧ Outputs c x :=
  Nat.sInf_mem (s := {n | ∃ c : Code, encode c = n ∧ Outputs c x})
    ⟨encode (Code.const x), Code.const x, rfl, outputs_const x⟩

#print axioms Describability.Chaitin.KC_spec

/-- The complexity measured in bit length is the binary length of the one measured by code number. -/
theorem KCbit_eq_size (x : ℕ) : KCbit x = Nat.size (KC x) := by
  obtain ⟨c₀, hc₀, ho₀⟩ := KC_spec x
  apply le_antisymm
  · exact Nat.sInf_le ⟨c₀, by rw [hc₀], ho₀⟩
  · unfold KCbit
    apply le_csInf (s := {n | ∃ c : Code, Nat.size (encode c) = n ∧ Outputs c x})
      ⟨Nat.size (encode c₀), c₀, rfl, ho₀⟩
    rintro n ⟨c, rfl, hc⟩
    exact Nat.size_le_size (KC_le hc)

#print axioms Describability.Chaitin.KCbit_eq_size

/-- A formal system for the complexity measured in bit length: it soundly and computably
enumerates its theorems "KC_bit(x) > m". -/
structure FormalSystemBit where
  thm : ℕ → Option (ℕ × ℕ)
  computable : Computable thm
  sound : ∀ k x m, thm k = some (x, m) → m < KCbit x

/-- `F` proves the statement "KC_bit(x) > m". -/
def FormalSystemBit.Proves (F : FormalSystemBit) (x m : ℕ) : Prop := ∃ k, F.thm k = some (x, m)

/-- Translating the bit system: "KC_bit(x) > m" ⇒ "KC(x) > 2^m − 1". -/
def FormalSystemBit.toKC (F : FormalSystemBit) : FormalSystem where
  thm k := (F.thm k).map fun p => (p.1, 2 ^ p.2 - 1)
  computable := by
    have hg : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => (p.1, 2 ^ p.2 - 1) :=
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.nat_sub.comp
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
          (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))).to_comp
    exact Computable.option_map F.computable hg
  sound k x m h := by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨x', m'⟩, hk, rfl, rfl⟩ := h
    have := F.sound k x' m' hk
    rw [KCbit_eq_size, Nat.lt_size] at this
    have h1 := Nat.two_pow_pos m'
    dsimp only
    omega

/-- In the paper: Theorem 3, with program length measured in bits (as the paper does): for every
sound, computably enumerated F there is c_F such that F proves the statement "KC_bit(x) > m"
for no x and no m ≥ c_F. -/
theorem thm3_bits (F : FormalSystemBit) : ∃ cF : ℕ, ∀ x m, cF ≤ m → ¬ F.Proves x m := by
  obtain ⟨c, hc⟩ := thm3 F.toKC
  refine ⟨c, fun x m hm ⟨k, hk⟩ => hc x (2 ^ m - 1) ?_ ⟨k, ?_⟩⟩
  · have := @Nat.lt_two_pow_self m
    omega
  · simp [FormalSystemBit.toKC, hk]

#print axioms Describability.Chaitin.thm3_bits

/-- In the paper: Theorem 3, the "in particular" part, in bits: for no observed data sequence ω↾n
does F prove that producing it requires a program longer than c_F bits. -/
theorem thm3_bits_data (F : FormalSystemBit) :
    ∃ cF : ℕ, ∀ l : List Bool, ¬ F.Proves (encode l) cF := by
  obtain ⟨cF, h⟩ := thm3_bits F
  exact ⟨cF, fun l => h (encode l) cF le_rfl⟩

#print axioms Describability.Chaitin.thm3_bits_data

end Describability.Chaitin
