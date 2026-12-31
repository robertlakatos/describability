import Bridge2bProofs
import NegativeLemmas

/-!
# The definitions and hypotheses of `Challenge2b.lean` say something

Every structure that is a parameter of a statement has an instance, every hypothesis can be
satisfied, and the definitions have examples on both sides.
-/

open MeasureTheory
open Describability.CantorSpace (coin half)

namespace NonVacuity2b

/-- A sequence that no program computes. -/
theorem exists_not_computable : ∃ ω : Behaviour, ¬ Computable ω :=
  let ⟨ω, h, _⟩ := Negative.exists_not_computable_ext []; ⟨ω, h⟩

#print axioms NonVacuity2b.exists_not_computable

/-- The constant sequence is computable. -/
theorem computable_const (b : Bool) : Computable (fun _ : ℕ => b) := Computable.const b

#print axioms NonVacuity2b.computable_const

/-- A printer exists; it prints the constant sequence with every program and no other sequence. -/
theorem printer_examples : ∃ P : BinaryPrinter, PrintsSequence P [] (fun _ => true) ∧
    ¬ PrintsSequence P [] (fun _ => false) :=
  ⟨⟨fun _ _ => some true, Computable.const _⟩, fun _ => rfl, fun h => by simpa using h 0⟩

#print axioms NonVacuity2b.printer_examples

/-- The random machine that never answers. -/
def silent : RandomBinaryMachine where
  run _ := none
  run_computable := Computable.const _
  coherent _ _ _ _ _ h := h

/-- It produces nothing. -/
theorem silent_event (x : Behaviour) : RandomMachineOutputEvent silent x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by simpa [silent] using h 0

#print axioms NonVacuity2b.silent_event

/-- Reading one entry of a longer list. -/
theorem getElem?_extends {s t : List Bool} {n : ℕ} {b : Bool} (h : ∃ u, t = s ++ u)
    (hs : s[n]? = some b) : t[n]? = some b := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hs
  rw [List.getElem?_append_left hn, hs]

#print axioms NonVacuity2b.getElem?_extends

/-- The random machine that prints its coin tosses. -/
def copy : RandomBinaryMachine where
  run p := p.1[p.2]?
  run_computable := Computable.list_getElem?
  coherent _ _ _ _ h := getElem?_extends h

/-- It produces x exactly on the coin sequence x. -/
theorem copy_event (x : Behaviour) : RandomMachineOutputEvent copy x = {x} := by
  ext r
  have hb : ∀ k n b, copy.run (boolPrefix r k, n) = some b ↔ n < k ∧ r n = b := by
    intro k n b
    simp only [copy, boolPrefix, List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hb⟩
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 ha
      rw [List.getElem_range] at h2
      rw [List.length_range] at h1
      exact ⟨h1, h2 ▸ hb⟩
    · rintro ⟨h, hb⟩
      exact ⟨n, by simp [h], hb⟩
  constructor
  · exact fun h => funext fun n => let ⟨k, hk⟩ := h n; ((hb k n _).1 hk).2
  · rintro rfl n
    exact ⟨n + 1, (hb _ _ _).2 ⟨n.lt_succ_self, rfl⟩⟩

#print axioms NonVacuity2b.copy_event

/-- The random machine that says yes to everything as soon as it has seen a toss “yes”. -/
def waiting : RandomBinaryMachine where
  run p := if p.1.any id then some true else none
  run_computable := by
    have h : Computable fun p : List Bool × ℕ => p.1.any id :=
      Describability.CantorSpace.computable_list_any Computable.fst Computable.snd
    exact (Computable.cond h (Computable.const (some true)) (Computable.const none)).of_eq
      fun p => by cases p.1.any id <;> rfl
  coherent s t _ b h hs := by
    obtain ⟨u, rfl⟩ := h
    cases ha : s.any id
    · simp [ha] at hs
    · simp only [List.any_append, ha, Bool.true_or]; simpa [ha] using hs

/-- It produces the constant “yes” exactly on the coin sequences that have a “yes”. -/
theorem waiting_event :
    RandomMachineOutputEvent waiting (fun _ => true) = {r | ∃ n, r n = true} := by
  ext r
  have h1 : ∀ k n, waiting.run (boolPrefix r k, n) = some true ↔ ∃ i < k, r i = true := by
    intro k n
    have : (boolPrefix r k).any id = true ↔ ∃ i < k, r i = true := by simp [boolPrefix]
    rw [← this]
    change (if (boolPrefix r k).any id then some true else none) = some true ↔ _
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun e => by simp at e, fun e => absurd e h⟩
  constructor
  · exact fun h => let ⟨k, hk⟩ := h 0; let ⟨i, _, hi⟩ := (h1 k 0).1 hk; ⟨i, hi⟩
  · exact fun ⟨i, hi⟩ n => ⟨i + 1, (h1 _ n).2 ⟨i, i.lt_succ_self, hi⟩⟩

#print axioms NonVacuity2b.waiting_event

/-- Production with positive probability occurs, and it can fail for a computable sequence. -/
theorem positive_examples (x : Behaviour) (hx : Computable x) :
    RandomlyProducesWithPositiveProbability (coin half) (Bridge2b.ignoring x hx) x ∧
      ¬ RandomlyProducesWithPositiveProbability (coin half) silent x := by
  have := Negative.fair.1
  constructor
  · rw [RandomlyProducesWithPositiveProbability, Bridge2b.ignoring_event, measure_univ]
    exact one_pos
  · rw [RandomlyProducesWithPositiveProbability, silent_event, measure_empty]
    exact lt_irrefl _

#print axioms NonVacuity2b.positive_examples

/-- A language that describes the law of the fair coin and nothing else. -/
def fairLanguage : LawDescriptionLanguage where
  wellFormed φ := φ = 0
  satisfies _ ν := ν = CoinBiasLaw (1 / 2)

/-- In that language the fair coin is describable and the coin with bias 1/3 is not. -/
theorem describable_examples : DescribableInLanguage fairLanguage (CoinBiasLaw (1 / 2)) ∧
    ¬ DescribableInLanguage fairLanguage (CoinBiasLaw (1 / 3)) := by
  refine ⟨⟨0, rfl, fun _ => Iff.rfl⟩, ?_⟩
  rintro ⟨φ, -, h⟩
  have h1 := congrFun ((h _).2 rfl) [true]
  rw [Bridge2b.coinBiasLaw_true, Bridge2b.coinBiasLaw_true] at h1
  norm_num at h1

#print axioms NonVacuity2b.describable_examples

/-- The law whose first observation is “yes” with probability p and whose later ones are “no”. -/
def firstLaw (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ConsistentBinaryLaw where
  cylinder
    | [] => 1
    | true :: s => if s.any id then 0 else p
    | false :: s => if s.any id then 0 else 1 - p
  nonnegative s := by
    rcases s with _ | ⟨_ | _, s⟩
    · exact zero_le_one
    · simp only; split_ifs <;> linarith
    · simp only; split_ifs <;> linarith
  empty := rfl
  consistency s := by
    rcases s with _ | ⟨_ | _, s⟩
    · simp
    · simp only [List.cons_append, List.any_append]
      cases s.any id <;> simp
    · simp only [List.cons_append, List.any_append]
      cases s.any id <;> simp

/-- The law of the fair coin is computable. -/
theorem fair_law : IsComputableBinaryLaw (Bridge2b.ofMeasure (coin half)) :=
  Bridge2b.isComputable_ofMeasure _ Describability.CantorSpace.coin_half_computableLaw

#print axioms NonVacuity2b.fair_law

/-- The bias √2/2. -/
theorem sqrt_bounds : 0 ≤ √2 / 2 ∧ √2 / 2 ≤ 1 := by
  have h : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact ⟨by positivity, by linarith⟩

#print axioms NonVacuity2b.sqrt_bounds

/-- A law whose first probability is not a quotient of two integers. -/
noncomputable def irrationalLaw : ConsistentBinaryLaw :=
  firstLaw (√2 / 2) sqrt_bounds.1 sqrt_bounds.2

/-- The first probability of a computable law is not √2/2. -/
theorem computable_ne (ν : ConsistentBinaryLaw) (h : IsComputableBinaryLaw ν) :
    ν.cylinder [true] ≠ √2 / 2 := by
  obtain ⟨q, -, h⟩ := h
  rw [h]
  intro e
  refine irrational_sqrt_two ⟨q [true] * 2, ?_⟩
  push_cast
  rw [e]; ring

#print axioms NonVacuity2b.computable_ne

/-- Hence that law is not computable in the sense of Appendix A.8. -/
theorem irrationalLaw_not_computable : ¬ IsComputableBinaryLaw irrationalLaw := fun h =>
  computable_ne _ h (by simp [irrationalLaw, firstLaw])

#print axioms NonVacuity2b.irrationalLaw_not_computable

/-- The strings of length 1. -/
theorem strings_one : binaryStringsOfLength 1 = {[false], [true]} := by decide

#print axioms NonVacuity2b.strings_one

/-- The total variation distance takes different values: two laws at distance 0 for n = 0, and at
distance 1 for n = 1. So the hypothesis of the second part of Theorem 6 can hold and can fail. -/
theorem totalVariation_examples :
    totalVariationPrefix (firstLaw 0 le_rfl zero_le_one) (firstLaw 1 zero_le_one le_rfl) 0 = 0 ∧
    totalVariationPrefix (firstLaw 0 le_rfl zero_le_one) (firstLaw 1 zero_le_one le_rfl) 1 = 1 := by
  constructor
  · have : binaryStringsOfLength 0 = {[]} := by decide
    simp [totalVariationPrefix, this, firstLaw]
  · rw [totalVariationPrefix, strings_one, Finset.sum_pair (by decide)]
    norm_num [firstLaw]

#print axioms NonVacuity2b.totalVariation_examples

/-- An event about one observation, and a set of strings that is no such event. -/
theorem prefixEvent_examples : IsPrefixEvent 1 {[true]} ∧ ¬ IsPrefixEvent 0 {[true]} := by
  constructor <;> simp [IsPrefixEvent]

#print axioms NonVacuity2b.prefixEvent_examples

/-- A Π⁰₁ class contains every sequence all of whose prefixes continue to a member. -/
theorem mem_of_prefixes {C : Set Behaviour} (h : IsPi01Class C) (ω : Behaviour)
    (hω : ∀ n, ∃ z ∈ C, boolPrefix z n = boolPrefix ω n) : ω ∈ C := by
  obtain ⟨T, -, -, rfl⟩ := h
  intro n
  obtain ⟨z, hz, e⟩ := hω n
  rw [← e]; exact hz n

#print axioms NonVacuity2b.mem_of_prefixes

/-- A sequence that is “no” up to n and “yes” from there. -/
theorem prefix_late (n : ℕ) : boolPrefix (fun i => decide (n ≤ i)) n = boolPrefix (fun _ => false) n :=
  List.map_congr_left fun i hi => by simpa using hi

#print axioms NonVacuity2b.prefix_late

/-- “There is a yes” is not a Π⁰₁ class. -/
theorem someYes_not_pi01 : ¬ IsPi01Class {ω | ∃ n, ω n = true} := fun h => by
  obtain ⟨n, hn⟩ := mem_of_prefixes h (fun _ => false) fun n =>
    ⟨fun i => decide (n ≤ i), ⟨n, by simp⟩, prefix_late n⟩
  exact Bool.noConfusion hn

#print axioms NonVacuity2b.someYes_not_pi01

/-- “There is a yes” is effectively verifiable in the limit. -/
theorem someYes_limit : EffectivelyVerifiableInLimit {ω : Behaviour | ∃ n, ω n = true} := by
  refine ⟨fun l => l.any id, Describability.CantorSpace.computable_list_any Computable.id
    Computable.snd, fun ω => ?_⟩
  simp only [EventuallySaysYes, Set.mem_ofPred_eq, boolPrefix, List.any_map, List.any_eq_true,
    List.mem_range]
  constructor
  · exact fun ⟨n, h⟩ => ⟨n + 1, fun k hk => ⟨n, hk, h⟩⟩
  · exact fun ⟨N, h⟩ => let ⟨n, _, h⟩ := h N le_rfl; ⟨n, h⟩

#print axioms NonVacuity2b.someYes_limit

/-- Trees: the full tree is one, the strings with a “yes” are none. -/
theorem tree_examples : IsBinaryTree (fun _ => true) ∧ ¬ IsBinaryTree fun s => s.any id :=
  ⟨fun _ _ _ => rfl, fun h => by simpa using h [] true rfl⟩

#print axioms NonVacuity2b.tree_examples

/-- Every sequence is a branch of the full tree, and none of them is isolated. -/
theorem fullTree_branches (x : Behaviour) :
    x ∈ TreeBranches (fun _ => true) ∧ ¬ IsIsolatedBranch (fun _ => true) x := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨n, h⟩
  have := congrFun (h (fun i => if i < n then x i else !x i) (fun _ => rfl)
    (List.map_congr_left fun i hi => by simp [List.mem_range.1 hi])) n
  simp at this

#print axioms NonVacuity2b.fullTree_branches

/-- The tree of the prefixes of one sequence. -/
noncomputable def pathTree (x : Behaviour) (s : List Bool) : Bool := decide (s = boolPrefix x s.length)

/-- It is a tree, and x is its only and isolated branch. -/
theorem pathTree_spec (x : Behaviour) : IsBinaryTree (pathTree x) ∧
    x ∈ TreeBranches (pathTree x) ∧ IsIsolatedBranch (pathTree x) x := by
  have hlen : ∀ (y : Behaviour) n, (boolPrefix y n).length = n := fun y n => by simp [boolPrefix]
  refine ⟨fun s b h => ?_, fun n => by simp [pathTree, hlen], 0, fun y hy _ => funext fun n => ?_⟩
  · simp only [pathTree, decide_eq_true_eq, List.length_append, List.length_singleton, boolPrefix,
      List.range_succ, List.map_append] at h ⊢
    exact decide_eq_true_iff.2 (List.append_inj_left' h rfl)
  · have h := hy (n + 1)
    rw [pathTree, decide_eq_true_iff, hlen] at h
    simp only [boolPrefix, List.range_succ, List.map_append, List.map_singleton] at h
    simpa using List.append_inj_right' h rfl

#print axioms NonVacuity2b.pathTree_spec

/-- The hypotheses of Lemma 8 can be satisfied: the constant “no” is the isolated branch of a
computable tree. -/
theorem hyp_spec_8 : ∃ T : List Bool → Bool, Computable T ∧ IsBinaryTree T ∧
    (fun _ => false) ∈ TreeBranches T ∧ IsIsolatedBranch T fun _ => false := by
  refine ⟨pathTree fun _ => false, ?_, pathTree_spec _⟩
  have h : Primrec fun s : List Bool => (s, (List.range s.length).map fun _ => false) :=
    Primrec.pair .id (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.const false).to₂)
  exact ((Primrec.eq.decide).comp (Primrec.fst.comp h) (Primrec.snd.comp h)).to_comp.of_eq
    fun s => rfl

#print axioms NonVacuity2b.hyp_spec_8

/-- The two hypotheses of Lemma 7 can be satisfied, and the conclusion of (b) can fail. -/
theorem hyp_spec_7 : EffectivelyVerifiableInLimit {ω : Behaviour | ∃ n, ω n = true} ∧
    EffectivelyRefutableWithCertainty (KK fun _ => false) ∧ ¬ IsPi01Class {ω | ∃ n, ω n = true} :=
  ⟨someYes_limit, Negative.refutable_zero, someYes_not_pi01⟩

#print axioms NonVacuity2b.hyp_spec_7

/-- Some set is not a uniform union of Π⁰₁ classes: there are more sets than sequences of trees. -/
theorem not_uniformUnion : ∃ H : Set Behaviour, ¬ UniformPi01Union H := by
  by_contra hall
  push Not at hall
  choose T _ _ h using hall
  have hinj : Function.Injective T := fun H H' e => Set.ext fun ω => by rw [h H, h H', e]
  let F : Set Behaviour → Behaviour := fun H n =>
    ((Encodable.decode (α := ℕ × List Bool) n).map (T H)).getD false
  refine Function.cantor_injective F fun H H' e => hinj (funext fun p => ?_)
  have e := congrFun e (Encodable.encode p)
  simp only [F, Encodable.encodek, Option.map_some, Option.getD_some] at e
  exact e

#print axioms NonVacuity2b.not_uniformUnion

end NonVacuity2b
