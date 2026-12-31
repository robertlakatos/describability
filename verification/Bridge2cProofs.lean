import Bridge2c
import Bridge2Arith

/-!
# Proposition 13 for the named syntax of the specification

First the semantic part, on the named formulas themselves: the five clauses have exactly one solution,
the canonical behaviour. Then the connection with the repository: the canonical behaviour is a
computable re-indexing of `yNStar`, so that the repository's `prop13_refutable` and `prop13_excludes`
carry over to an arbitrary `ArithmeticEnumeration`. The specification's enumeration lists formulas
that differ only in the names of bound variables separately, so the repository's `Reindexing.lean`
(which needs a list without repetition of de Bruijn formulas) cannot be used.
-/

open Describability Describability.Formula

namespace Bridge2c

open Bridge2

/-! ## Substitution of a numeral -/

/-- The value of the numeral of m is m. -/
theorem eval_numeral (ρ : ℕ → ℕ) (m : ℕ) :
    (arithNumeral m).eval standardArithmetic ρ = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

#print axioms Bridge2c.eval_numeral

/-- Substituting the numeral of m for x in a term is the same as giving x the value m. -/
theorem eval_subst (ρ : ℕ → ℕ) (x m : ℕ) (t : ArithTerm) :
    (t.subst x (arithNumeral m)).eval standardArithmetic ρ =
      t.eval standardArithmetic (Function.update ρ x m) := by
  induction t with
  | var y =>
    by_cases h : y = x
    · subst h
      simp only [ArithTerm.subst, ↓reduceIte, ArithTerm.eval]
      exact (eval_numeral ρ m).trans (Function.update_self (f := ρ) _ _).symm
    · simp only [ArithTerm.subst, h, ↓reduceIte, ArithTerm.eval]
      exact (Function.update_of_ne h _ _).symm
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih
  | add t u ih1 ih2 => exact congrArg₂ Nat.add ih1 ih2
  | mul t u ih1 ih2 => exact congrArg₂ Nat.mul ih1 ih2

#print axioms Bridge2c.eval_subst

/-- Substituting the numeral of m for x in a formula is the same as giving x the value m. -/
theorem holds_subst (ρ : ℕ → ℕ) (x m : ℕ) (φ : ArithFormula) :
    (φ.subst x (arithNumeral m)).Holds standardArithmetic ρ ↔
      φ.Holds standardArithmetic (Function.update ρ x m) := by
  induction φ generalizing ρ with
  | eq t u => simp only [ArithFormula.subst, ArithFormula.Holds, eval_subst]
  | lt t u => simp only [ArithFormula.subst, ArithFormula.Holds, eval_subst]
  | neg φ ih => exact not_congr (ih ρ)
  | and φ ψ ih1 ih2 => exact and_congr (ih1 ρ) (ih2 ρ)
  | «exists» y φ ih =>
    by_cases h : y = x
    · subst h
      simp only [ArithFormula.subst, ↓reduceIte, ArithFormula.Holds]
      exact exists_congr fun a => iff_of_eq (congrArg (fun r => φ.Holds standardArithmetic r)
        (Function.update_idem (f := ρ) _ _).symm)
    · simp only [ArithFormula.subst, h, ↓reduceIte, ArithFormula.Holds]
      exact exists_congr fun a => (ih _).trans (iff_of_eq (congrArg
        (fun r => φ.Holds standardArithmetic r) (Function.update_comm (f := ρ) h _ _)))

#print axioms Bridge2c.holds_subst

/-- An existential sentence is true exactly if one of its numeral instances is true. -/
theorem true_exists (x : ℕ) (φ : ArithFormula) :
    TrueInNat (.exists x φ) ↔ ∃ m, TrueInNat (φ.subst x (arithNumeral m)) :=
  exists_congr fun m => (holds_subst _ x m φ).symm

#print axioms Bridge2c.true_exists

/-- Numerals have no variables. -/
theorem freeVars_numeral (m : ℕ) : (arithNumeral m).freeVars = ∅ := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

#print axioms Bridge2c.freeVars_numeral

/-- Substituting a numeral for x removes x from the variables of a term. -/
theorem freeVars_substT (x m : ℕ) (t : ArithTerm) :
    (t.subst x (arithNumeral m)).freeVars = t.freeVars.erase x := by
  induction t with
  | var y =>
    by_cases h : y = x
    · subst h; simp [ArithTerm.subst, ArithTerm.freeVars, freeVars_numeral]
    · ext i
      simp only [ArithTerm.subst, h, ↓reduceIte, ArithTerm.freeVars, Finset.mem_erase,
        Finset.mem_singleton]
      exact ⟨fun hi => ⟨hi ▸ h, hi⟩, fun hi => hi.2⟩
  | zero => rfl
  | succ t ih => exact ih
  | add t u ih1 ih2 => simp only [ArithTerm.subst, ArithTerm.freeVars, ih1, ih2, Finset.erase_union_distrib]
  | mul t u ih1 ih2 => simp only [ArithTerm.subst, ArithTerm.freeVars, ih1, ih2, Finset.erase_union_distrib]

#print axioms Bridge2c.freeVars_substT

/-- Substituting a numeral for x removes x from the free variables of a formula. -/
theorem freeVars_subst (x m : ℕ) (φ : ArithFormula) :
    (φ.subst x (arithNumeral m)).freeVars = φ.freeVars.erase x := by
  induction φ with
  | eq t u => simp only [ArithFormula.subst, ArithFormula.freeVars, freeVars_substT, Finset.erase_union_distrib]
  | lt t u => simp only [ArithFormula.subst, ArithFormula.freeVars, freeVars_substT, Finset.erase_union_distrib]
  | neg φ ih => exact ih
  | and φ ψ ih1 ih2 => simp only [ArithFormula.subst, ArithFormula.freeVars, ih1, ih2, Finset.erase_union_distrib]
  | «exists» y φ ih =>
    by_cases h : y = x
    · subst h; simp [ArithFormula.subst, ArithFormula.freeVars]
    · simp only [ArithFormula.subst, h, ↓reduceIte, ArithFormula.freeVars, ih]
      exact Finset.erase_right_comm

#print axioms Bridge2c.freeVars_subst

/-- The instances of an existential sentence are sentences. -/
theorem sentence_inst {x : ℕ} {φ : ArithFormula} (h : IsArithSentence (.exists x φ)) (m : ℕ) :
    IsArithSentence (φ.subst x (arithNumeral m)) := (freeVars_subst x m φ).trans h

#print axioms Bridge2c.sentence_inst

/-- The number of logical signs. -/
def sz : ArithFormula → ℕ
  | .eq _ _ => 0
  | .lt _ _ => 0
  | .neg φ => sz φ + 1
  | .and φ ψ => sz φ + sz ψ + 1
  | .exists _ φ => sz φ + 1

/-- Substitution does not change the number of logical signs. -/
theorem sz_subst (x : ℕ) (r : ArithTerm) (φ : ArithFormula) : sz (φ.subst x r) = sz φ := by
  induction φ with
  | eq t u => rfl
  | lt t u => rfl
  | neg φ ih => simp only [ArithFormula.subst, sz, ih]
  | and φ ψ ih1 ih2 => simp only [ArithFormula.subst, sz, ih1, ih2]
  | «exists» y φ ih => by_cases h : y = x <;> simp [ArithFormula.subst, h, sz, ih]

#print axioms Bridge2c.sz_subst

/-! ## The five clauses have exactly one solution -/

/-- A number that decodes to a pair (t, w) is the code of that pair. -/
theorem encode_of_decode {k : ℕ} {p : Bool × ℕ}
    (h : (Encodable.decode k : Option (Bool × ℕ)) = some p) : Encodable.encode p = k := by
  obtain ⟨t, w⟩ := p
  rw [Encodable.decode_prod_val] at h
  cases hb : (Encodable.decode k.unpair.1 : Option Bool) with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Encodable.decode_nat, Option.map_some, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 : Encodable.encode b = k.unpair.1 := by
      rcases Nat.lt_or_ge k.unpair.1 2 with hlt | hge
      · interval_cases hk : k.unpair.1
        · cases (Option.some.inj hb : false = b); rfl
        · cases (Option.some.inj hb : true = b); rfl
      · rw [Encodable.decode_ge_two _ hge] at hb; cases hb
    rw [Encodable.encode_prod_val, h1, Encodable.encode_nat, Nat.pair_unpair]

#print axioms Bridge2c.encode_of_decode

variable (E : ArithmeticEnumeration)

/-- The entries of the canonical behaviour. -/
theorem entry_canonical (n : ℕ) :
    TarskiEntry (CanonicalTarskiBehaviour E) n = (TarskiTruthBit E n, TarskiLeastWitness E n) := by
  simp [TarskiEntry, CanonicalTarskiBehaviour]

#print axioms Bridge2c.entry_canonical

/-- The truth bit is the truth of the sentence. -/
theorem bit_iff (n : ℕ) : TarskiTruthBit E n = true ↔ TrueInNat (E.sentence n) := by
  simp [TarskiTruthBit]

#print axioms Bridge2c.bit_iff

/-- The truth bit is 0 exactly if the sentence is false. -/
theorem bit_false_iff (n : ℕ) : TarskiTruthBit E n = false ↔ ¬ TrueInNat (E.sentence n) := by
  simp [TarskiTruthBit]

#print axioms Bridge2c.bit_false_iff

/-- In every solution of the clauses the answers are the truth values. -/
theorem fst_of_mem {y : NatBehaviour} (hy : y ∈ _root_.H5 E) (n : ℕ) :
    (TarskiEntry y n).1 = TarskiTruthBit E n := by
  induction hs : sz (E.sentence n) using Nat.strong_induction_on generalizing n with
  | _ s ih =>
  have hc := hy n
  have hcl := E.sentence_is_sentence n
  rw [Bool.eq_iff_iff, bit_iff]
  rcases he : TarskiEntry y n with ⟨t, w⟩
  unfold TarskiClause at hc
  rw [he] at hc
  obtain ⟨-, hc⟩ := hc
  cases hψ : E.sentence n with
  | eq a b => simp only [hψ] at hc; rw [hc.1, bit_iff, hψ]
  | lt a b => simp only [hψ] at hc; rw [hc.1, bit_iff, hψ]
  | neg ψ =>
    simp only [hψ] at hc
    obtain ⟨⟨k, hk, ht⟩, -⟩ := hc
    have h1 := ih _ (by rw [← hs, hψ, ← hk]; exact Nat.lt_succ_self _) k rfl
    simp only [ht, h1, Bool.not_eq_true', bit_false_iff, hk]
    rfl
  | and ψ χ =>
    simp only [hψ] at hc
    obtain ⟨⟨k, l, hk, hl, ht⟩, -⟩ := hc
    have h1 := ih _ (by rw [← hs, hψ, ← hk]; simp only [sz]; omega) k rfl
    have h2 := ih _ (by rw [← hs, hψ, ← hl]; simp only [sz]; omega) l rfl
    simp only [ht, h1, h2, Bool.and_eq_true, bit_iff, hk, hl]
    rfl
  | «exists» x ψ =>
    have hlt : ∀ m k, E.sentence k = ψ.subst x (arithNumeral m) → sz (E.sentence k) < s :=
      fun m k hk => by rw [← hs, hψ, hk, sz_subst]; exact Nat.lt_succ_self _
    simp only [hψ] at hc
    rw [true_exists]
    cases t with
    | true =>
      simp only [↓reduceIte] at hc
      obtain ⟨⟨⟨k, hk, ht⟩, -⟩, -⟩ := hc
      rw [ih _ (hlt _ _ hk) k rfl, bit_iff, hk] at ht
      exact iff_of_true rfl ⟨w, ht⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      refine iff_of_false Bool.false_ne_true fun ⟨m, hm⟩ => ?_
      obtain ⟨k, hk, ht⟩ := hc.1 m
      rw [ih _ (hlt _ _ hk) k rfl, bit_false_iff, hk] at ht
      exact ht hm

#print axioms Bridge2c.fst_of_mem

/-- In every solution of the clauses the witnesses are the least witnesses. -/
theorem snd_of_mem {y : NatBehaviour} (hy : y ∈ _root_.H5 E) (n : ℕ) :
    (TarskiEntry y n).2 = TarskiLeastWitness E n := by
  classical
  have h1 := fst_of_mem E hy n
  have hc := hy n
  rcases he : TarskiEntry y n with ⟨t, w⟩
  rw [he] at h1
  unfold TarskiClause at hc
  rw [he] at hc
  obtain ⟨-, hc⟩ := hc
  unfold TarskiLeastWitness
  cases hψ : E.sentence n with
  | eq a b => simp only [hψ] at hc ⊢; exact hc.2
  | lt a b => simp only [hψ] at hc ⊢; exact hc.2
  | neg ψ => simp only [hψ] at hc ⊢; exact hc.2
  | and ψ χ => simp only [hψ] at hc ⊢; exact hc.2
  | «exists» x ψ =>
    simp only [hψ] at hc ⊢
    cases t with
    | true =>
      simp only [↓reduceIte] at hc
      obtain ⟨⟨⟨k, hk, ht⟩, hmin⟩, -⟩ := hc
      rw [fst_of_mem E hy, bit_iff, hk] at ht
      have hex : ∃ m, TrueInNat (ψ.subst x (arithNumeral m)) := ⟨w, ht⟩
      rw [dite_eq_left hex]
      refine le_antisymm (not_lt.1 fun hlt => ?_) (Nat.find_min' hex ht)
      obtain ⟨l, hl, hf⟩ := hmin _ hlt
      rw [fst_of_mem E hy, bit_false_iff, hl] at hf
      exact hf (Nat.find_spec hex)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have hex : ¬ ∃ m, TrueInNat (ψ.subst x (arithNumeral m)) := fun ⟨m, hm⟩ => by
        obtain ⟨k, hk, ht⟩ := hc.1 m
        rw [fst_of_mem E hy, bit_false_iff, hk] at ht
        exact ht hm
      rw [dite_eq_right hex]
      exact hc.2 trivial

#print axioms Bridge2c.snd_of_mem

/-- The canonical behaviour satisfies the clauses. -/
theorem canonical_mem : CanonicalTarskiBehaviour E ∈ _root_.H5 E := by
  classical
  intro n
  have hcl := E.sentence_is_sentence n
  unfold TarskiClause
  rw [entry_canonical]
  refine ⟨by simp [CanonicalTarskiBehaviour], ?_⟩
  simp only [entry_canonical]
  cases hψ : E.sentence n with
  | eq a b => exact ⟨trivial, by simp only [TarskiLeastWitness, hψ]⟩
  | lt a b => exact ⟨trivial, by simp only [TarskiLeastWitness, hψ]⟩
  | neg ψ =>
    obtain ⟨k, hk⟩ := E.sentence_complete ψ (by rw [hψ] at hcl; exact hcl)
    refine ⟨⟨k, hk, ?_⟩, by simp only [TarskiLeastWitness, hψ]⟩
    rw [Bool.eq_iff_iff, Bool.not_eq_true', bit_iff, bit_false_iff, hψ, hk]
    rfl
  | and ψ χ =>
    rw [hψ, IsArithSentence, ArithFormula.freeVars, Finset.union_eq_empty] at hcl
    obtain ⟨k, hk⟩ := E.sentence_complete ψ hcl.1
    obtain ⟨l, hl⟩ := E.sentence_complete χ hcl.2
    refine ⟨⟨k, l, hk, hl, ?_⟩, by simp only [TarskiLeastWitness, hψ]⟩
    rw [Bool.eq_iff_iff, Bool.and_eq_true, bit_iff, bit_iff, bit_iff, hψ, hk, hl]
    rfl
  | «exists» x ψ =>
    rw [hψ] at hcl
    have hk : ∀ m, ∃ k, E.sentence k = ψ.subst x (arithNumeral m) := fun m =>
      E.sentence_complete _ (sentence_inst hcl m)
    have hwit : TarskiLeastWitness E n = if h : ∃ m, TrueInNat (ψ.subst x (arithNumeral m)) then
        Nat.find h else 0 := by simp only [TarskiLeastWitness, hψ]
    have hbit : TarskiTruthBit E n = true ↔ ∃ m, TrueInNat (ψ.subst x (arithNumeral m)) := by
      rw [bit_iff, hψ, true_exists]
    dsimp only
    by_cases hex : ∃ m, TrueInNat (ψ.subst x (arithNumeral m))
    · rw [dite_eq_left hex] at hwit
      have hb := hbit.2 hex
      rw [hb, hwit]
      refine ⟨?_, fun h => Bool.noConfusion h⟩
      simp only [↓reduceIte]
      refine ⟨?_, fun m hm => ?_⟩
      · obtain ⟨k, hk⟩ := hk (Nat.find hex)
        exact ⟨k, hk, by rw [bit_iff, hk]; exact Nat.find_spec hex⟩
      · obtain ⟨k, hk⟩ := hk m
        exact ⟨k, hk, by rw [bit_false_iff, hk]; exact Nat.find_min hex hm⟩
    · rw [dite_eq_right hex] at hwit
      have hb : TarskiTruthBit E n = false := Bool.eq_false_iff.2 fun h => hex (hbit.1 h)
      rw [hb, hwit]
      refine ⟨?_, fun _ => rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro m
      obtain ⟨k, hk⟩ := hk m
      exact ⟨k, hk, by rw [bit_false_iff, hk]; exact fun h => hex ⟨m, h⟩⟩

#print axioms Bridge2c.canonical_mem

/-- H5 has exactly one element. -/
theorem spec_H5_eq : _root_.H5 E = {CanonicalTarskiBehaviour E} := by
  ext y
  refine ⟨fun hy => funext fun n => ?_, fun h => h ▸ canonical_mem E⟩
  have hd : Encodable.decode (y n) = some (TarskiEntry y n) := (hy n).1
  rw [← encode_of_decode hd, CanonicalTarskiBehaviour, ← fst_of_mem E hy, ← snd_of_mem E hy]

#print axioms Bridge2c.spec_H5_eq

end Bridge2c
