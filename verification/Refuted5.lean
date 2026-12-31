import NonVacuity4b
import NonVacuity2c
import Bridge2b

/-!
# The statements of `Challenge5.lean`: which are true, false or empty

`Challenge5.lean`, as frozen in commit `d2b9d79`, does not compile (`fordito-uzenetek-4.md`), so this file
does not import it and Comparator cannot be run on it. The definitions marked "Copied from" are copied from it word for
word, with three exceptions, without which they do not compile:

* the field name `notation` is a keyword of Lean and is written `«notation»`;
* `UniversalBinaryPrinter` takes the missing instance `Primcodable BinaryPrinter` as a parameter, so what is
  proved about it holds for every coding of the printers;
* `OracleJump` is `noncomputable` and uses classical decidability.

The theorems named `spec_…_true` have the statement of the specification, `spec_…_false` its negation.

| Statement | Result |
| --- | --- |
| `spec_3`, `spec_3_data` | empty: `UniversalBinaryPrinter` has no instance |
| `spec_15_W`, `spec_15_O`, `spec_22d` | false: the enumeration need not contain every program |
| `spec_18c_refutable`, `spec_18c_limit` | false: the condition is weaker than the notion of the paper |
| `spec_21e_computable` | false: every judge is computable in the sense of the definition |
| `spec_18d_O`, `spec_22d_halting` | true for every set and every oracle in place of the given ones |
| `spec_21d_thm9`, `spec_21d_cor10`, `spec_21d_thm14` | true |
-/

open MeasureTheory
open scoped ENNReal
open Describability.CantorSpace (coin half)

namespace Frozen5

/-! ## Theorem 3 -/

/-- Diagonalization: a printer whose output is a total computable function does not print every sequence that
some printer prints. Auxiliary lemma of the refutations; it uses no coding of the printers. -/
theorem not_all_printed (output : BinaryProgram → ℕ → Option Bool)
    (hc : Computable fun p : BinaryProgram × ℕ => output p.1 p.2) :
    ¬ ∀ (P : BinaryPrinter) (p : BinaryProgram) (x : Behaviour), PrintsSequence P p x →
      ∃ q, PrintsSequence ⟨output, hc⟩ q x := by
  intro h
  let g : ℕ → Option Bool := fun n =>
    (Encodable.decode n : Option BinaryProgram).bind fun p => output p n
  have hg : Computable g := Computable.option_bind Computable.decode
    (hc.comp (Computable.snd.pair Computable.fst)).to₂
  have hx : Computable fun n => !((g n).getD false) :=
    Primrec.not.to_comp.comp (Computable.option_getD hg (Computable.const false))
  obtain ⟨q, hq⟩ := h ⟨fun _ n => some !((g n).getD false),
    Computable.option_some.comp (hx.comp Computable.snd)⟩ [] _ fun _ => rfl
  have h1 : output q (Encodable.encode q) = some !((g (Encodable.encode q)).getD false) := hq _
  have h2 : g (Encodable.encode q) = output q (Encodable.encode q) := by simp [g]
  rw [h2, h1] at h1
  simp at h1

#print axioms Frozen5.not_all_printed

/-- Copied from `Challenge5.lean`: “A program is a finite binary string, and a fixed universal machine
imitates every other machine with constant additive overhead.” (A.8, B.3) -/
structure UniversalBinaryPrinter [Primcodable BinaryPrinter] where
  output : BinaryProgram → ℕ → Option Bool
  output_computable : Computable (fun p : BinaryProgram × ℕ => output p.1 p.2)
  translate : BinaryPrinter → BinaryProgram → BinaryProgram
  translate_computable :
    Computable (fun z : BinaryPrinter × BinaryProgram => translate z.1 z.2)
  overhead : BinaryPrinter → ℕ
  overhead_bound : ∀ P p x, PrintsSequence P p x →
    ∃ q, PrintsSequence ⟨output, output_computable⟩ q x ∧
      q.length ≤ p.length + overhead P

set_option linter.concreteInstances false in
/-- `nonempty_UniversalBinaryPrinter` is false: there is no universal printer in this sense, whatever coding of the
printers is added. Label: refutation of a specified statement. -/
theorem nonempty_UniversalBinaryPrinter_false [Primcodable BinaryPrinter] :
    ¬ Nonempty UniversalBinaryPrinter := fun ⟨U⟩ =>
  not_all_printed U.output U.output_computable fun P p x h =>
    let ⟨q, hq, _⟩ := U.overhead_bound P p x h; ⟨q, hq⟩

#print axioms Frozen5.nonempty_UniversalBinaryPrinter_false

set_option linter.concreteInstances false in
/-- So `nonempty_ComplexityFormalSystem`, `spec_3` and `spec_3_data` speak of nothing: every statement about all
universal printers holds, also the opposite one. Label: emptiness of specified statements. -/
theorem spec_3_empty [Primcodable BinaryPrinter] (P : UniversalBinaryPrinter → Prop)
    (U : UniversalBinaryPrinter) : P U :=
  (nonempty_UniversalBinaryPrinter_false ⟨U⟩).elim

#print axioms Frozen5.spec_3_empty

/-! ## Corollary 15 and the recognition of O -/

/-- Copied from `Challenge5.lean`: “A program index is interpreted by a computable stage-bounded simulation;
its possibly undefined value is the union of its finite computations.” (A.8, indices of programs) -/
structure PartialComputableIndexing where
  run : ℕ × ℕ × ℕ → Option ℕ
  run_computable : Computable run
  deterministic : ∀ e n s t a b,
    run (e, n, s) = some a → run (e, n, t) = some b → a = b

/-- An instance in which no program ever halts. Nothing in the structure asks that the enumeration contain every
partial computable function. -/
def emptyIndexing : PartialComputableIndexing where
  run _ := none
  run_computable := Computable.const none
  deterministic _ _ _ _ _ _ h := nomatch h

/-- `nonempty_PartialComputableIndexing`. Label: specified statement, true. -/
theorem nonempty_PartialComputableIndexing_true : Nonempty PartialComputableIndexing :=
  ⟨emptyIndexing⟩

#print axioms Frozen5.nonempty_PartialComputableIndexing_true

/-- Copied from `Challenge5.lean`: “The partial function φ_e(n) is defined with value v if some finite
simulation stage returns v.” (A.8) -/
def Evaluates (E : PartialComputableIndexing) (e n v : ℕ) : Prop :=
  ∃ s, E.run (e, n, s) = some v

/-- Copied from `Challenge5.lean`: “If φ_e gives 0 or 1 on every input, it computes a binary relation.”
(A.8, indices of programs) -/
def IsTotalBinaryIndex (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  ∀ n, ∃ b : Bool, Evaluates E e n (if b then 1 else 0)

/-- Copied from `Challenge5.lean`: “The relation computed by φ_e is a≤b iff φ_e(⟨a,b⟩)=1.”
(A.8, indices of programs) -/
def IndexRelation (E : PartialComputableIndexing) (e a b : ℕ) : Prop :=
  Evaluates E e (Nat.pair a b) 1

/-- Copied from `Challenge5.lean`: “The field of the ordering consists of the numbers a with a≤a.”
(A.8, indices of programs) -/
def IndexField (E : PartialComputableIndexing) (e : ℕ) : Set ℕ :=
  {a | IndexRelation E e a a}

/-- Copied from `Challenge5.lean`: “The relation can hold only between elements of the field.” (A.8) -/
def IsFieldSupported (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  ∀ a b, IndexRelation E e a b → a ∈ IndexField E e ∧ b ∈ IndexField E e

/-- Copied from `Challenge5.lean`: “The indices whose computed relation is a well-ordering form W.”
(Corollary 15, B.15) -/
def WellOrderingIndex (E : PartialComputableIndexing) (e : ℕ) : Prop :=
  IsTotalBinaryIndex E e ∧ IsFieldSupported E e ∧
    WellFounded (fun a b => IndexRelation E e a b ∧ a ≠ b) ∧
    ∀ a, a ∈ IndexField E e → ∃ b, IndexRelation E e b a ∨ b = a

/-- `spec_15_W` is false: with the empty enumeration W is empty, and the empty set is not Π¹₁-complete. Label:
refutation of a specified statement. -/
theorem spec_15_W_false : ¬ ∀ E : PartialComputableIndexing,
    Pi11Complete {e : ℕ | WellOrderingIndex E e} := by
  intro h
  have he : {e : ℕ | WellOrderingIndex emptyIndexing e} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e ⟨ht, _⟩ => by
      obtain ⟨b, s, hs⟩ := ht 0
      exact nomatch hs
  exact NonVacuity2c.pi11Complete_examples.2.2 (he ▸ h emptyIndexing)

#print axioms Frozen5.spec_15_W_false

/-- A second gap, independent of the enumeration: `WellOrderingIndex` does not ask that two elements of the field be
comparable. The relation “equal” counts as a well-ordering of all numbers. Label: remark on a specified
definition. -/
theorem wellOrderingIndex_not_linear : ∃ (E : PartialComputableIndexing) (e : ℕ), WellOrderingIndex E e ∧
    0 ∈ IndexField E e ∧ 1 ∈ IndexField E e ∧ ¬ IndexRelation E e 0 1 ∧ ¬ IndexRelation E e 1 0 := by
  let E : PartialComputableIndexing :=
    { run := fun p => some (if p.2.1.unpair.1 = p.2.1.unpair.2 then 1 else 0)
      run_computable := by
        have hu : Primrec fun p : ℕ × ℕ × ℕ => p.2.1.unpair :=
          Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
        exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu)
          (Primrec.snd.comp hu)) (Primrec.const 1) (Primrec.const 0))).to_comp
      deterministic := fun e n s t a b h1 h2 => Option.some.inj (h1.symm.trans h2) }
  have hR : ∀ a b, IndexRelation E 0 a b ↔ a = b := fun a b => by
    simp [IndexRelation, Evaluates, E]
  refine ⟨E, 0, ⟨fun n => ⟨decide (n.unpair.1 = n.unpair.2), 0, by simp [E]⟩, fun a b _ =>
    ⟨(hR a a).2 rfl, (hR b b).2 rfl⟩, ⟨fun a => ⟨a, fun b hb => absurd ((hR b a).1 hb.1) hb.2⟩⟩,
    fun a _ => ⟨a, Or.inr rfl⟩⟩, (hR 0 0).2 rfl, (hR 1 1).2 rfl, ?_, ?_⟩ <;> simp [hR]

#print axioms Frozen5.wellOrderingIndex_not_linear

/-- Copied from `Challenge5.lean`, with `«notation»` for `notation`: “The smallest system of notations satisfying the
stated closure and transitivity conditions is Kleene's O.” (A.8, Kleene's O) -/
structure KleeneNotationSystem (E : PartialComputableIndexing) where
  «notation» : Set ℕ
  less : ℕ → ℕ → Prop
  one : 1 ∈ «notation»
  successor : ∀ a, a ∈ «notation» →
    2 ^ a ∈ «notation» ∧ less a (2 ^ a)
  limit : ∀ e, (∀ n, ∃ a, Evaluates E e n a ∧ a ∈ «notation») →
    (∀ n, ∀ a b, Evaluates E e n a → Evaluates E e (n + 1) b →
      less a b) →
      3 * 5 ^ e ∈ «notation»
  transitive : ∀ a b c, less a b → less b c → less a c

/-- `nonempty_KleeneNotationSystem`: all numbers, with the relation that always holds. Label: specified statement,
true. -/
theorem nonempty_KleeneNotationSystem_true (E : PartialComputableIndexing) :
    Nonempty (KleeneNotationSystem E) :=
  ⟨⟨Set.univ, fun _ _ => True, trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ => trivial,
    fun _ _ _ _ _ => trivial⟩⟩

#print axioms Frozen5.nonempty_KleeneNotationSystem_true

/-- The numbers 1, 2, 2², 2^(2²), …. -/
def tower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ tower n

/-- The sequence is computable. -/
theorem computable_tower : Computable tower := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec tower := by
    refine (Primrec.nat_rec₁ (f := fun _ m => 2 ^ m) 1
      (hpow.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih => simp only [tower, ← ih]
  exact h.to_comp

#print axioms Frozen5.computable_tower

/-- With the empty enumeration there are no limit notations: the common elements of the systems are 1, 2, 2², …. -/
theorem common_notations : {a : ℕ | ∀ S : KleeneNotationSystem emptyIndexing, a ∈ S.notation} =
    Set.range tower := by
  ext a
  constructor
  · intro h
    refine h ⟨Set.range tower, fun _ _ => True, ⟨0, rfl⟩, ?_, ?_, fun _ _ _ _ _ => trivial⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨⟨n + 1, rfl⟩, trivial⟩
    · intro e he
      obtain ⟨_, ⟨s, hs⟩, _⟩ := he 0
      exact nomatch hs
  · rintro ⟨n, rfl⟩ S
    induction n with
    | zero => exact S.one
    | succ n ih => exact (S.successor _ ih).1

#print axioms Frozen5.common_notations

/-- `spec_15_O` is false: with the empty enumeration the common elements of the systems form a computably
enumerable set, and such a set is not Π¹₁-complete. Label: refutation of a specified statement. -/
theorem spec_15_O_false : ¬ ∀ E : PartialComputableIndexing,
    Pi11Complete {a : ℕ | ∀ S : KleeneNotationSystem E, a ∈ S.notation} := by
  intro h
  have h1 := h emptyIndexing
  rw [common_notations] at h1
  obtain ⟨f, hf, hr⟩ := h1.2 _ NonVacuity2c.pi11Complete_examples.2.1.1
  refine Describability.not_sigma11_O ((Bridge.spec_sigma11_iff _).1
    ⟨fun p => (p.2.head?.map fun k => decide (tower k = f p.1)).getD true, ?_, fun a => ?_⟩)
  · refine Computable.option_getD (Computable.option_map
      (Primrec.list_head?.to_comp.comp Computable.snd) ?_) (Computable.const true)
    exact (Primrec.eq.decide.to_comp.comp (computable_tower.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst))).to₂
  · rw [hr a]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun _ => k, fun n => ?_⟩
      cases n with
      | zero => rfl
      | succ n => simp [natPrefix, List.range_succ_eq_map, hk]
    · rintro ⟨x, hx⟩
      exact ⟨x 0, by simpa [natPrefix, List.range_succ_eq_map] using hx 1⟩

#print axioms Frozen5.spec_15_O_false

/-- Every function with the values 0 and 1 is computable from its own values, written as numbers. -/
theorem computable_from_itself (y : NatBehaviour) : OracleComputableFrom y fun n => decide (y n = 1) := by
  refine ⟨⟨fun p => p.1[p.2]?.map fun a => decide (a = 1), ?_, ?_⟩, fun n => ⟨n + 1, ?_⟩⟩
  · exact (Primrec.option_map (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.eq.decide.comp Primrec.snd (Primrec.const 1)).to₂).to_comp
  · rintro s t n b ⟨u, rfl⟩ h
    obtain ⟨a, ha, hb⟩ := Option.map_eq_some_iff.1 h
    have hn : n < s.length := (List.getElem?_eq_some_iff.1 ha).1
    simp only [List.getElem?_append_left hn, ha, Option.map_some, hb]
  · simp [natPrefix]

#print axioms Frozen5.computable_from_itself

/-- Copied from `Challenge5.lean`, with `«notation»` for `notation`: “Kleene's O is the set of numbers that belong
to every notation system satisfying the defining conditions.” (A.8) -/
noncomputable def KleeneOCharacteristic (E : PartialComputableIndexing) : Behaviour := by
  classical
  exact fun n => decide (∀ S : KleeneNotationSystem E, n ∈ S.notation)

/-- `spec_18d_O` for every sequence of yes–no answers: the oracle is the sequence itself. -/
theorem spec_18d_all (χ : Behaviour) : ∃ x : NatBehaviour, OracleComputableFrom x χ := by
  refine ⟨fun n => if χ n then 1 else 0, ?_⟩
  convert computable_from_itself (fun n => if χ n then 1 else 0) using 2 with n
  cases χ n <;> simp

#print axioms Frozen5.spec_18d_all

/-- `spec_18d_O` is true, but it says nothing about O (`spec_18d_all`). Label: specified statement, true. -/
theorem spec_18d_O_true (E : PartialComputableIndexing) :
    ∃ x : NatBehaviour, OracleComputableFrom x (KleeneOCharacteristic E) :=
  spec_18d_all _

#print axioms Frozen5.spec_18d_O_true

/-! ## Proposition 18(c) -/

/-- Copied from `Challenge5.lean`: “A relative method reads only finite prefixes of the oracle and of the
respondent's sequence.” (B.18(c)) -/
structure RelativeBinaryMethod where
  run : List ℕ × List Bool × ℕ → Option Bool
  run_computable : Computable run
  coherentOracle : ∀ o o' a n b,
    (∃ t, o' = o ++ t) → run (o, a, n) = some b →
      run (o', a, n) = some b
  coherentInput : ∀ o a a' n b,
    (∃ t, a' = a ++ t) → run (o, a, n) = some b →
      run (o, a', n) = some b

/-- Copied from `Challenge5.lean`: “A relative method eventually gives the correct yes/no answer on each
sequence.” (B.18(c)) -/
def RelativeLimitDecides (M : RelativeBinaryMethod) (x : NatBehaviour)
    (H : Set Behaviour) : Prop :=
  ∀ ω, (ω ∈ H ↔ ∃ N, ∀ n, N ≤ n →
    ∃ k, M.run (natPrefix x k, boolPrefix ω k, n) = some true)

/-- Copied from `Challenge5.lean`: “A relative method refutes a singleton with certainty.” (B.18(c)) -/
def RelativeCertainRefuter (M : RelativeBinaryMethod) (x : NatBehaviour)
    (χ : Behaviour) : Prop :=
  ∀ ω, (ω = χ ↔ ∀ n, ∃ k,
    M.run (natPrefix x k, boolPrefix ω k, n) = some false)

open Nat.Partrec (Code)

/-- The n-th program halts on the input 0 within k steps. -/
def haltsBy (n k : ℕ) : Bool := (Code.evaln k (Denumerable.ofNat Code n) 0).isSome

open Classical in
/-- The answers to the halting problem. -/
noncomputable def haltBits : Behaviour := fun n => decide (∃ k, haltsBy n k = true)

/-- A program that has halted stays halted. -/
theorem haltsBy_mono {n k l : ℕ} (h : k ≤ l) (hk : haltsBy n k = true) : haltsBy n l = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hk
  exact Option.isSome_iff_exists.2 ⟨a, Code.evaln_mono h ha⟩

#print axioms Frozen5.haltsBy_mono

/-- Halting within k steps is decidable. -/
theorem computable_haltsBy : Computable₂ haltsBy :=
  (Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd
    ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0)))).to_comp

#print axioms Frozen5.computable_haltsBy

/-- The halting problem is not computable. -/
theorem haltBits_not_computable : ¬ Computable haltBits := by
  classical
  intro h
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.2
    ⟨fun c => haltBits (Encodable.encode c), h.comp Computable.encode, ?_⟩)
  funext c
  simp only [haltBits, haltsBy, Denumerable.ofNat_encode, decide_eq_true_eq, eq_iff_iff,
    Option.isSome_iff_exists, Part.dom_iff_mem]
  exact ⟨fun ⟨a, ha⟩ => (Code.evaln_complete.1 ha).imp fun k hk => ⟨a, hk⟩,
    fun ⟨k, a, ha⟩ => ⟨a, Code.evaln_sound ha⟩⟩

#print axioms Frozen5.haltBits_not_computable

/-- One check, with the number ⟨n, s⟩: if the n-th answer is yes, the n-th program has halted within as many
steps as answers have been seen; if it is no, the program has not halted within s steps. -/
def check (a : List Bool) (m : ℕ) : Bool :=
  (a[m.unpair.1]?.map fun b => bif b then haltsBy m.unpair.1 a.length
    else !haltsBy m.unpair.1 m.unpair.2).getD false

/-- The check is computable. -/
theorem computable_check : Computable₂ check := by
  have hn : Primrec fun p : List Bool × ℕ => p.2.unpair := Primrec.unpair.comp Primrec.snd
  refine Computable.option_getD (Computable.option_map (Primrec.list_getElem?.comp Primrec.fst
    (Primrec.fst.comp hn)).to_comp ?_) (Computable.const false)
  exact Computable.cond Computable.snd
    (computable_haltsBy.comp (Computable.fst.comp (hn.to_comp.comp Computable.fst))
      (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
    (Primrec.not.to_comp.comp (computable_haltsBy.comp
      (Computable.fst.comp (hn.to_comp.comp Computable.fst))
      (Computable.snd.comp (hn.to_comp.comp Computable.fst))))

#print axioms Frozen5.computable_check

/-- A check that succeeds keeps succeeding when more answers are seen. -/
theorem check_append {a t : List Bool} {m : ℕ} (h : check a m = true) : check (a ++ t) m = true := by
  unfold check at h ⊢
  cases ha : a[m.unpair.1]? with
  | none => rw [ha] at h; exact Bool.noConfusion h
  | some b =>
    have hn := (List.getElem?_eq_some_iff.1 ha).1
    rw [List.getElem?_append_left hn, ha]
    rw [ha] at h
    cases b with
    | false => exact h
    | true => exact haltsBy_mono (by simp) h

#print axioms Frozen5.check_append

/-- The method that gives the verdict v when the check succeeds. It does not use the oracle. -/
def checker (v : Bool) : RelativeBinaryMethod where
  run p := bif check p.2.1 p.2.2 then some v else none
  run_computable := Computable.cond (computable_check.comp (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)) (Computable.const _) (Computable.const _)
  coherentOracle _ _ _ _ _ _ h := h
  coherentInput := by
    rintro _ a _ n b ⟨t, rfl⟩ h
    change (bif check a n then some v else none) = some b at h
    change (bif check (a ++ t) n then some v else none) = some b
    cases hc : check a n with
    | false => rw [hc] at h; exact nomatch h
    | true => rw [check_append hc]; rw [hc] at h; exact h

/-- What it means that the check ⟨n, s⟩ succeeds at some time. -/
theorem checker_iff (v : Bool) (x : NatBehaviour) (ω : Behaviour) (n s : ℕ) :
    (∃ k, (checker v).run (natPrefix x k, boolPrefix ω k, Nat.pair n s) = some v) ↔
      (ω n = true → ∃ k, haltsBy n k = true) ∧ (ω n = false → haltsBy n s = false) := by
  have hrun : ∀ k, (checker v).run (natPrefix x k, boolPrefix ω k, Nat.pair n s) = some v ↔
      n < k ∧ (bif ω n then haltsBy n k else !haltsBy n s) = true := fun k => by
    change (bif check (boolPrefix ω k) (Nat.pair n s) then some v else none) = some v ↔ _
    by_cases hk : n < k <;> simp [check, boolPrefix, hk, Bool.cond_eq_ite]
  simp only [hrun]
  cases hω : ω n with
  | false => simpa using fun _ => ⟨n + 1, Nat.lt_succ_self n⟩
  | true =>
    simp only [Bool.cond_true, forall_const, reduceCtorEq, false_imp_iff, and_true]
    exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨max (n + 1) k,
      lt_of_lt_of_le n.lt_succ_self (le_max_left _ _), haltsBy_mono (le_max_right _ _) hk⟩⟩

#print axioms Frozen5.checker_iff

/-- The checks succeed for the answers to the halting problem … -/
theorem checker_haltBits (v : Bool) (x : NatBehaviour) (m : ℕ) :
    ∃ k, (checker v).run (natPrefix x k, boolPrefix haltBits k, m) = some v := by
  classical
  rw [← Nat.pair_unpair m, checker_iff]
  refine ⟨fun h => of_decide_eq_true h, fun h => ?_⟩
  have := of_decide_eq_false h
  push Not at this
  simpa using this m.unpair.2

#print axioms Frozen5.checker_haltBits

/-- … and for no other sequence do they succeed from some point on. -/
theorem eq_haltBits {v : Bool} {x : NatBehaviour} {ω : Behaviour} {N : ℕ}
    (h : ∀ m, N ≤ m → ∃ k, (checker v).run (natPrefix x k, boolPrefix ω k, m) = some v) :
    ω = haltBits := by
  classical
  have h' : ∀ n s, N ≤ s → _ := fun n s hs =>
    (checker_iff v x ω n s).1 (h _ (hs.trans (Nat.right_le_pair n s)))
  funext n
  cases hω : ω n with
  | true => exact (decide_eq_true ((h' n N le_rfl).1 hω)).symm
  | false =>
    refine (decide_eq_false ?_).symm
    rintro ⟨k, hk⟩
    have := (h' n (max N k) (le_max_left _ _)).2 hω
    rw [haltsBy_mono (le_max_right _ _) hk] at this
    exact Bool.noConfusion this

#print axioms Frozen5.eq_haltBits

/-- The halting problem is not computable from the zero sequence. -/
theorem haltBits_not_from_zero : ¬ OracleComputableFrom (fun _ => 0 : NatBehaviour) haltBits := fun h =>
  haltBits_not_computable (Describability.Oracle.RecFn.computable (Computable.const 0)
    ((Bridge4b.spec_oracleComputableFrom_iff _ _).1 h))

#print axioms Frozen5.haltBits_not_from_zero

/-- `spec_18c_refutable` is false. In `RelativeCertainRefuter` the sequence is χ if for every n some finite part
of it is accepted; refutation with certainty asks that every other sequence be rejected by a finite part of it.
Counterexample: χ is the halting problem and x is zero. Label: refutation of a specified statement. -/
theorem spec_18c_refutable_false : ¬ ∀ (x : NatBehaviour) (χ : Behaviour),
    (∃ M : RelativeBinaryMethod, RelativeCertainRefuter M x χ) ↔ OracleComputableFrom x χ := fun h =>
  haltBits_not_from_zero ((h _ _).1 ⟨checker false, fun _ =>
    ⟨fun e => e ▸ checker_haltBits false _, fun hk => eq_haltBits (N := 0) fun m _ => hk m⟩⟩)

#print axioms Frozen5.spec_18c_refutable_false

/-- `spec_18c_limit` is false, with the same counterexample: `RelativeLimitDecides` asks for each large n only that
some finite part of the sequence be accepted. Label: refutation of a specified statement. -/
theorem spec_18c_limit_false : ¬ ∀ (x : NatBehaviour) (χ : Behaviour),
    (∃ M : RelativeBinaryMethod, RelativeLimitDecides M x {χ}) ↔ OracleComputableFrom x χ := fun h =>
  haltBits_not_from_zero ((h _ _).1 ⟨checker true, fun _ =>
    ⟨fun e => ⟨0, fun m _ => (show _ = haltBits from e) ▸ checker_haltBits true _ m⟩,
      fun ⟨_, hN⟩ => eq_haltBits hN⟩⟩)

#print axioms Frozen5.spec_18c_limit_false

/-! ## Theorem 21(d) -/

/-- `nonempty_ComputableRandomizedMethod`. Label: specified statement, true. -/
theorem nonempty_ComputableRandomizedMethod_true :
    ∃ J : RandomizedMethod, ComputableRandomizedMethod J := by
  obtain ⟨J, hJ, -⟩ := (Bridge4b.spec_effTwoSided_iff K (1 / 2)).2
    (Describability.RandomJudge.twoSided_trivial le_rfl K)
  exact ⟨J, hJ⟩

#print axioms Frozen5.nonempty_ComputableRandomizedMethod_true

/-- `nonempty_IsFairCoinMeasure`. Label: specified statement, true. -/
theorem nonempty_IsFairCoinMeasure_true : ∃ μ : Measure Behaviour, IsFairCoinMeasure μ :=
  ⟨_, Negative.fair⟩

#print axioms Frozen5.nonempty_IsFairCoinMeasure_true

/-- `spec_21d_thm9`: Theorem 9 for computable judges using randomness. Label: specified statement, true (from
`RandomJudge.random_thm9`). -/
theorem spec_21d_thm9_true (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (p : ℝ) (hp : 1 / 2 < p) (J : RandomizedMethod)
    (hcomp : ComputableRandomizedMethod J)
    (hver : VerifiesWithReliability μ J H p) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  obtain ⟨ω, hω⟩ := hH
  have hp1 : p ≤ 1 := (hver.1 ω hω).trans measureReal_le_one
  exact (Describability.RandomJudge.random_thm9 hp hp1
    ((Bridge4b.spec_effTwoSided_iff H p).1 ⟨J, hcomp, hver⟩) ⟨ω, hω⟩ hno).ge

#print axioms Frozen5.spec_21d_thm9_true

/-- `spec_21d_cor10`: Corollary 10 for computable judges using randomness. Label: specified statement, true. -/
theorem spec_21d_cor10_true (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ)
    (H : Set Behaviour) (hH : H.Nonempty) (hno : ExcludesEveryMachine H)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ ∃ p : ℝ, 1 / 2 < p ∧ ∃ J : RandomizedMethod,
      ComputableRandomizedMethod J ∧ VerifiesWithReliability μ J H p := fun ⟨p, hp, J, hJ, hv⟩ =>
  absurd (spec_21d_thm9_true μ hfair H hH hno p hp J hJ hv) (not_le.2 hsmall)

#print axioms Frozen5.spec_21d_cor10_true

/-- `spec_21d_thm14`: Theorem 14 for computable judges using randomness. Label: specified statement, true (from
`NonVacuity4b.limitFormat_iff`). -/
theorem spec_21d_thm14_true (μ : Measure Behaviour) (hfair : IsFairCoinMeasure μ) (f : ℕ → ℕ) :
    HasRandomizedNatLimitWitnessFormat μ f ↔ Hyperarithmetical f := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  exact NonVacuity4b.limitFormat_iff f

#print axioms Frozen5.spec_21d_thm14_true

/-! ## Theorem 21(e) -/

/-- Copied from `Challenge5.lean`: “A questioning judge is computable when its questions and verdicts are
obtained from finite coin prefixes by computable procedures.” (B.21(e)) -/
def ComputableQuestioningJudge (J : RandomizedQuestioningJudge) : Prop :=
  ∃ qrun : List (ℕ × Bool) × List Bool → Option ℕ,
  ∃ vrun : List (ℕ × Bool) × List Bool → Option Bool,
    Computable qrun ∧ Computable vrun ∧
    (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
    (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

/-- Every questioning judge is computable in this sense: the definition does not ask that a procedure keep its
answer, so a procedure that gives every answer at some time will do. Label: remark on a specified definition. -/
theorem every_judge_computable (J : RandomizedQuestioningJudge) : ComputableQuestioningJudge J := by
  refine ⟨fun p => some p.2.length, fun p => some (decide (p.2.length = 1)),
    Computable.option_some.comp (Computable.list_length.comp Computable.snd),
    Computable.option_some.comp (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.const 1)).to_comp, fun s r => ⟨J.question s r, by simp [boolPrefix]⟩, fun s r => ?_⟩
  cases h : J.verdict s r with
  | false => exact ⟨0, by simp [boolPrefix]⟩
  | true => exact ⟨1, by simp [boolPrefix]⟩

#print axioms Frozen5.every_judge_computable

/-- `nonempty_RandomizedQuestioningJudge`. Label: specified statement, true. -/
theorem nonempty_RandomizedQuestioningJudge_true : Nonempty RandomizedQuestioningJudge :=
  NonVacuity4b.randomizedQuestioningJudge_nonempty

#print axioms Frozen5.nonempty_RandomizedQuestioningJudge_true

/-- `nonempty_ComputableQuestioningJudge`. Label: specified statement, true. -/
theorem nonempty_ComputableQuestioningJudge_true :
    ∃ J : RandomizedQuestioningJudge, ComputableQuestioningJudge J :=
  nonempty_RandomizedQuestioningJudge_true.elim fun J => ⟨J, every_judge_computable J⟩

#print axioms Frozen5.nonempty_ComputableQuestioningJudge_true

/-- The judge that asks the questions 0, 1, 2, … and gives the verdicts of a method, without coins. -/
def askInOrder (M : Method) : RandomizedQuestioningJudge where
  question s _ := s.length
  question_event _ _ := MeasurableSet.const _
  verdict s _ := M (s.map Prod.snd)
  verdict_event _ _ := MeasurableSet.const _

/-- Its transcript shows the initial segments of the answers. -/
theorem askInOrder_transcript (M : Method) (ω r : Behaviour) (n : ℕ) :
    randomizedQuestioningTranscript (askInOrder M) ω r n = (List.range n).map fun i => (i, ω i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [randomizedQuestioningTranscript, ih]
    simp [askInOrder, List.range_succ]

#print axioms Frozen5.askInOrder_transcript

/-- `spec_21e_computable` is false, because its condition says nothing (`every_judge_computable`). Counterexample: the
judge that verifies K in the limit by a non-computable method; no computable passive judge settles on yes for the same
sequences of tosses. Label: refutation of a specified statement (from Theorem 22(a) and 22(b)). -/
theorem spec_21e_computable_false : ¬ ∀ (J : RandomizedQuestioningJudge)
    (_hcomp : ComputableQuestioningJudge J),
    ∃ P : RandomizedMethod, ComputableRandomizedMethod P ∧ ∀ ω r,
      (∃ N, ∀ n, N ≤ n →
        J.verdict (randomizedQuestioningTranscript J ω r n) r = true) ↔
      (∃ N, ∀ n, N ≤ n → P.verdict (boolPrefix ω n) r = true) := by
  intro h
  obtain ⟨M, hM⟩ := Negative.exists_method_K
  obtain ⟨P, hP, hs⟩ := h (askInOrder M) (every_judge_computable _)
  have hv : ∀ ω n r, (askInOrder M).verdict
      (randomizedQuestioningTranscript (askInOrder M) ω r n) r = M (boolPrefix ω n) := fun ω n r => by
    rw [askInOrder_transcript]
    simp [askInOrder, boolPrefix, Function.comp_def]
  simp only [hv] at hs
  have hset : ∀ ω, SettledYesEvent P ω = {_r | ω ∈ K} := fun ω =>
    Set.ext fun r => (hs ω r).symm.trans (hM ω).symm
  have h1 : Describability.RandomJudge.EffTwoSided 1 K := (Bridge4b.spec_effTwoSided_iff K 1).1
    ⟨P, hP, fun ω hω => by simp [ProbabilityOfYes, hset, hω],
      fun ω hω => by simp [ProbabilityOfYes, hset, hω]⟩
  exact Describability.MachineSide.K_not_effLimitVerifiable
    ((Describability.RandomJudge.effTwoSided_iff (by norm_num) le_rfl _).1 h1)

#print axioms Frozen5.spec_21e_computable_false

/-! ## Theorem 22(d) -/

/-- Copied from `Challenge5.lean`: “An oracle program is evaluated from finite prefixes of its oracle.” (A.8, jump) -/
structure OracleProgramEnumeration where
  run : ℕ × List Bool × ℕ → Option Bool
  run_computable : Computable run
  coherent : ∀ e s t k b, (∃ u, t = s ++ u) →
    run (e, s, k) = some b → run (e, t, k) = some b

/-- An instance in which no program ever halts. Nothing in the structure asks that the enumeration contain every
oracle program. -/
def emptyPrograms : OracleProgramEnumeration where
  run _ := none
  run_computable := Computable.const none
  coherent _ _ _ _ _ _ h := nomatch h

/-- `nonempty_OracleProgramEnumeration`. Label: specified statement, true. -/
theorem nonempty_OracleProgramEnumeration_true : Nonempty OracleProgramEnumeration := ⟨emptyPrograms⟩

#print axioms Frozen5.nonempty_OracleProgramEnumeration_true

open Classical in
/-- Copied from `Challenge5.lean`, with classical decidability: “The jump of x is the set of oracle programs that
halt with oracle x.” (A.8, B.22(d)) -/
noncomputable def OracleJump (E : OracleProgramEnumeration) (x : NatBehaviour) : NatBehaviour :=
  fun e => if ∃ k, E.run (e, boolPrefix (fun n => x n ≠ 0) k, k) = some true
    then 1 else 0

/-- Copied from `Challenge5.lean`: “The empty oracle is the computable oracle with no positive entries.”
(A.8, B.22(d)) -/
def EmptyOracle : NatBehaviour := fun _ => 0

/-- Copied from `Challenge5.lean`: “An oracle is high when its jump computes the double jump of the empty
oracle.” (B.22(d)) -/
def HighOracle (E : OracleProgramEnumeration) (x : NatBehaviour) : Prop :=
  OracleComputableFrom (OracleJump E x)
    (fun n => decide (OracleJump E (OracleJump E EmptyOracle) n = 1))

/-- `spec_22d` is false: with the empty enumeration every jump is zero, so every oracle is high; but K is not
verifiable in the limit from a computable oracle. Label: refutation of a specified statement (from Theorem 22(d),
`HighOracle.not_high_of_computable`). -/
theorem spec_22d_false : ¬ ∀ (E : OracleProgramEnumeration) (x : NatBehaviour),
    RelVerifiesInLimit x K ↔ HighOracle E x := by
  intro h
  have hz : ∀ x, OracleJump emptyPrograms x = EmptyOracle := fun x => by
    funext e
    simp [OracleJump, emptyPrograms, EmptyOracle]
  have hh : HighOracle emptyPrograms EmptyOracle := by
    unfold HighOracle
    simp only [hz]
    exact computable_from_itself _
  exact Describability.HighOracle.not_high_of_computable (Computable.const 0)
    ((Describability.HighOracle.K_effLimitVerifiableRel_iff _).1
      ((Bridge4b.spec_relVerifiesInLimit_iff _ _).1 ((h emptyPrograms EmptyOracle).2 hh)))

#print axioms Frozen5.spec_22d_false

/-- `spec_22d_halting` is true for every enumeration, because a sequence is computable from itself. Label: specified
statement, true. -/
theorem spec_22d_halting_true (E : OracleProgramEnumeration) :
    HighOracle E (OracleJump E EmptyOracle) := computable_from_itself _

#print axioms Frozen5.spec_22d_halting_true

end Frozen5
