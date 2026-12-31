import Bridge2bRational

/-!
# The bridges for Theorems 4–8 as specified in `Challenge2b.lean`

The random machine of the specification keeps its answer when more coin tosses are read; the
machine of the repository answers when it is first defined. For the machines of the specification the
two readings agree. The laws of the specification are functions on the finite strings; Theorem 6 is
proved for them without extending them to measures first.
-/

open MeasureTheory
open Describability Describability.CantorSpace

namespace Bridge2b

/-- The machine of the repository that belongs to a machine of the specification: the answers
“no” and “yes” are printed as 0 and 1. -/
def toMachine (Φ : RandomBinaryMachine) : List Bool → ℕ → Option ℕ :=
  fun l n => (Φ.run (l, n)).map Bool.toNat

/-- That machine is computable. -/
theorem computable_toMachine (Φ : RandomBinaryMachine) : Computable₂ (toMachine Φ) :=
  Computable.option_map (f := fun p : List Bool × ℕ => Φ.run p) (g := fun _ b => Bool.toNat b)
    Φ.run_computable ((Primrec.dom_bool _).to_comp.comp Computable.snd)

#print axioms Bridge2b.computable_toMachine

/-- A longer prefix extends a shorter one. -/
theorem boolPrefix_extends (r : Behaviour) {k l : ℕ} (h : k ≤ l) :
    ∃ u, boolPrefix r l = boolPrefix r k ++ u := by
  rw [Bridge.spec_boolPrefix_eq, Bridge.spec_boolPrefix_eq, ← take_pref r h]
  exact ⟨_, (List.take_append_drop k _).symm⟩

#print axioms Bridge2b.boolPrefix_extends

/-- One output bit: some prefix gives it exactly when the first defined answer is that bit. -/
theorem outputs_iff (Φ : RandomBinaryMachine) (r : Behaviour) (n : ℕ) (b : Bool) :
    (∃ k, Φ.run (boolPrefix r k, n) = some b) ↔ Outputs (toMachine Φ) r n b.toNat := by
  have hd : ∀ k, toMachine Φ (prefN r k) n = (Φ.run (boolPrefix r k, n)).map Bool.toNat :=
    fun k => by rw [toMachine, Bridge.boolPrefix_eq_prefN]
  constructor
  · rintro ⟨k, hk⟩
    classical
    have hex : ∃ k, (Φ.run (boolPrefix r k, n)).isSome := ⟨k, by simp [hk]⟩
    refine ⟨Nat.find hex, ?_, fun L' hL' => ?_⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
      have hle : Nat.find hex ≤ k := Nat.find_min' hex (by simp [hk])
      have := Φ.coherent _ _ n c (boolPrefix_extends r hle) hc
      rw [hk, Option.some.injEq] at this
      change toMachine Φ (prefN r _) n = _
      rw [hd, hc, this]; rfl
    · have := Nat.find_min hex hL'
      change toMachine Φ (prefN r _) n = _
      rw [hd]
      simpa using this
  · rintro ⟨L, hL, -⟩
    replace hL : toMachine Φ (prefN r L) n = some b.toNat := hL
    rw [hd, Option.map_eq_some_iff] at hL
    obtain ⟨c, hc, hcb⟩ := hL
    refine ⟨L, hc.trans (congrArg some ?_)⟩
    revert hcb; cases b <;> cases c <;> simp

#print axioms Bridge2b.outputs_iff

/-- The event that the machine produces a sequence is the event of the repository. -/
theorem outputEvent_eq (Φ : RandomBinaryMachine) (x : Behaviour) :
    RandomMachineOutputEvent Φ x = Produces (toMachine Φ) fun n => (x n).toNat := by
  ext r
  exact forall_congr' fun n => outputs_iff Φ r n (x n)

#print axioms Bridge2b.outputEvent_eq

/-- Realizing KK_f is producing the answers of f. -/
theorem abilityEvent_eq (Φ : RandomBinaryMachine) (f : ℕ → Bool) :
    RandomMachineAbilityEvent Φ f = RandomMachineOutputEvent Φ f := rfl

#print axioms Bridge2b.abilityEvent_eq

/-- The machine that prints a computable sequence and ignores the coin. -/
def ignoring (x : Behaviour) (hx : Computable x) : RandomBinaryMachine where
  run p := some (x p.2)
  run_computable := Computable.option_some.comp (hx.comp Computable.snd)
  coherent _ _ _ _ _ h := h

/-- It produces the sequence on every coin sequence. -/
theorem ignoring_event (x : Behaviour) (hx : Computable x) :
    RandomMachineOutputEvent (ignoring x hx) x = Set.univ :=
  Set.eq_univ_of_forall fun _ _ => ⟨0, rfl⟩

#print axioms Bridge2b.ignoring_event

/-- The strings of length n are those of the repository. -/
theorem mem_binaryStringsOfLength (n : ℕ) (s : List Bool) :
    s ∈ binaryStringsOfLength n ↔ s.length = n := by
  simp only [binaryStringsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨s.get, List.ofFn_get s⟩

#print axioms Bridge2b.mem_binaryStringsOfLength

/-- The two finite sets of strings of length n agree. -/
theorem binaryStringsOfLength_eq (n : ℕ) : binaryStringsOfLength n = W n := by
  ext s; rw [mem_binaryStringsOfLength, mem_W]

#print axioms Bridge2b.binaryStringsOfLength_eq

/-- The probabilities of the strings of length n add up to 1. -/
theorem sum_cylinder (μ : ConsistentBinaryLaw) (n : ℕ) : ∑ s ∈ W n, μ.cylinder s = 1 := by
  induction n with
  | zero =>
    have : W 0 = {[]} := by ext s; simp [mem_W]
    rw [this, Finset.sum_singleton, μ.empty]
  | succ n ih =>
    have hW : W (n + 1) = (W n).image (· ++ [false]) ∪ (W n).image (· ++ [true]) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_image, mem_W]
      constructor
      · intro h
        have hne : s ≠ [] := by rintro rfl; simp at h
        have hs := List.dropLast_append_getLast hne
        have hl : s.dropLast.length = n := by simp [h]
        cases hb : s.getLast hne <;> rw [hb] at hs
        · exact .inl ⟨_, hl, hs⟩
        · exact .inr ⟨_, hl, hs⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ht]
    have hd : Disjoint ((W n).image (· ++ [false])) ((W n).image (· ++ [true])) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h2
      simpa using (List.append_inj_right' hu rfl)
    rw [hW, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => List.append_cancel_right h,
      Finset.sum_image fun a _ b _ h => List.append_cancel_right h, ← Finset.sum_add_distrib, ← ih]
    exact Finset.sum_congr rfl fun s _ => (μ.consistency s).symm

#print axioms Bridge2b.sum_cylinder

/-- A probability measure on the sequences gives a law of the specification. -/
noncomputable def ofMeasure (ν : Measure Cantor) [IsProbabilityMeasure ν] : ConsistentBinaryLaw where
  cylinder s := ν.real (cyl s)
  nonnegative _ := measureReal_nonneg
  empty := by
    have : cyl [] = Set.univ := Set.eq_univ_of_forall fun _ => by simp [cyl, pref]
    rw [this, probReal_univ]
  consistency s := by
    have hu : cyl s = cyl (s ++ [false]) ∪ cyl (s ++ [true]) := by
      ext ω
      have h1 : ∀ b, ω ∈ cyl (s ++ [b]) ↔ ω ∈ cyl s ∧ ω s.length = b := by
        intro b
        simp only [cyl, Set.mem_ofPred_eq, List.length_append, List.length_singleton, pref,
          List.ofFn_succ_last]
        constructor
        · intro h
          have h' := List.append_inj' h rfl
          exact ⟨h'.1, by simpa using h'.2⟩
        · rintro ⟨h, rfl⟩
          exact congrArg (· ++ [ω s.length]) h
      rw [Set.mem_union, h1, h1]
      cases ω s.length <;> simp
    have hd : Disjoint (cyl (s ++ [false])) (cyl (s ++ [true])) := by
      have := pairwiseDisjoint_cyl (s.length + 1) {s ++ [false], s ++ [true]} (by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [mem_W])
      exact this (by simp) (by simp) (by simp)
    rw [hu, measureReal_union hd (measurableSet_cyl _)]

/-- If the measure is computable in the sense of the repository, then the law is computable. -/
theorem isComputable_ofMeasure (ν : Measure Cantor) [IsProbabilityMeasure ν] (h : ComputableLaw ν) :
    IsComputableBinaryLaw (ofMeasure ν) := by
  obtain ⟨P, hP, h⟩ := h
  refine ⟨fun s => ((P s).1 : ℚ) / ((P s).2 : ℚ), computable_div (Computable.fst.comp hP)
    (Computable.snd.comp hP) fun s => (h s).1, fun s => ?_⟩
  exact (h s).2.trans (by push_cast; rfl)

#print axioms Bridge2b.isComputable_ofMeasure

/-- Theorem 6 for the laws of the specification, also for n = 0. -/
theorem exists_computable_law (μ : ConsistentBinaryLaw) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ConsistentBinaryLaw, IsComputableBinaryLaw ν ∧ totalVariationPrefix μ ν n ≤ ε := by
  classical
  have hs₀ : List.replicate n false ∈ W n := mem_W.2 (by simp)
  obtain ⟨D, hD, a, hsum, herr⟩ := approx (W n) hs₀ μ.cylinder μ.nonnegative (sum_cylinder μ n) hε
  set tbl := (allLists n).map a with htbl
  have hsum' : ∑ t ∈ W n, tblFun n tbl t = D := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun t ht => tblFun_map n a ht
  have := law_isProb (tblFun n tbl) D n hD.ne' hsum'
  refine ⟨ofMeasure (law (tblFun n tbl) D n),
    isComputable_ofMeasure _ (law_computable n tbl D hD.ne'), ?_⟩
  have hcyl : ∀ s ∈ W n, (law (tblFun n tbl) D n).real (cyl s) = (a s : ℝ) / D := by
    intro s hs
    have hsn := mem_W.1 hs
    rw [law_real_cyl _ _ _ hD.ne', hsn, Nat.sub_self, pow_zero, mul_one]
    congr 2
    have hterm : ∀ t ∈ W n, cond (agreeB n t s) (tblFun n tbl t) 0 = if t = s then a s else 0 := by
      intro t ht
      have hagree := agreeB_same (mem_W.1 ht) hsn
      by_cases h : t = s
      · subst h
        simp only [hagree.2 rfl, Bool.cond_true, ite_true]
        exact tblFun_map n a ht
      · have : agreeB n t s = false := by
          cases hb : agreeB n t s
          · rfl
          · exact absurd (hagree.1 hb) h
        simp [h, this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hs]
  have e : ∑ s ∈ W n, |μ.cylinder s - (ofMeasure (law (tblFun n tbl) D n)).cylinder s| =
      ∑ s ∈ W n, |μ.cylinder s - (a s : ℝ) / D| :=
    Finset.sum_congr rfl fun s hs => congrArg (fun z => |μ.cylinder s - z|) (hcyl s hs)
  rw [totalVariationPrefix, binaryStringsOfLength_eq, e]
  linarith

#print axioms Bridge2b.exists_computable_law

/-- The events: half of the L¹ distance bounds the difference of the probabilities. -/
theorem abs_event_le (μ ν : ConsistentBinaryLaw) (n : ℕ) (A : Finset (List Bool))
    (hA : IsPrefixEvent n A) :
    |PrefixEventProbability μ A - PrefixEventProbability ν A| ≤ totalVariationPrefix μ ν n := by
  classical
  have h := abs_sum_filter_le (W n) (fun s => μ.cylinder s - ν.cylinder s)
    (by rw [Finset.sum_sub_distrib, sum_cylinder, sum_cylinder, sub_self]) (· ∈ A)
  have hF : (W n).filter (· ∈ A) = A := by
    ext s; rw [Finset.mem_filter, mem_W]; exact ⟨fun h => h.2, fun h => ⟨hA s h, h⟩⟩
  rw [hF, Finset.sum_sub_distrib] at h
  rw [totalVariationPrefix, binaryStringsOfLength_eq, PrefixEventProbability, PrefixEventProbability]
  linarith

#print axioms Bridge2b.abs_event_le

/-- The first value of the law of a coin is its bias. -/
theorem coinBiasLaw_true (p : ℝ) : CoinBiasLaw p [true] = p := by simp [CoinBiasLaw]

#print axioms Bridge2b.coinBiasLaw_true

/-- The branches of a tree are the set `C` of the repository. -/
theorem treeBranches_eq (T : List Bool → Bool) : TreeBranches T = C T := by
  ext ω; simp only [TreeBranches, Set.mem_ofPred_eq, Bridge.spec_boolPrefix_eq, C]

#print axioms Bridge2b.treeBranches_eq

/-- Closed under removing the last bit is closed under initial segments. -/
theorem isBinaryTree_iff (T : List Bool → Bool) : IsBinaryTree T ↔ IsTree T := by
  constructor
  · rintro h σ τ ⟨u, rfl⟩ hT
    induction u using List.reverseRecOn with
    | nil => simpa using hT
    | append_singleton u b ih => exact ih (h (τ ++ u) b (by simpa using hT))
  · exact fun h s b hT => h _ _ (List.prefix_append _ _) hT

#print axioms Bridge2b.isBinaryTree_iff

/-- The Π⁰₁ classes of the specification are those of the repository. -/
theorem isPi01Class_iff (H : Set Behaviour) :
    IsPi01Class H ↔ ∃ B : List Bool → Bool, Computable B ∧ H = C B := by
  rw [pi01_iff_tree]
  simp only [IsPi01Class, isBinaryTree_iff, treeBranches_eq]

#print axioms Bridge2b.isPi01Class_iff

/-- A hypothesis verified in the limit by a computable method is a uniform union of Π⁰₁ classes:
the i-th tree holds the strings on which the method says yes from the i-th stage on. -/
theorem uniformUnion_of_limit {H : Set Behaviour} (h : EffLimitVerifiable H) : UniformPi01Union H := by
  obtain ⟨M, hM, hMH⟩ := h
  refine ⟨fun p => treeOf (fun s => !decide (p.1 ≤ s.length) || M s) p.2, ?_, fun i s b hT => ?_,
    fun ω => ?_⟩
  · have hr : Computable fun p : ℕ × List Bool => List.range (p.2.length + 1) :=
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))).to_comp
    have ht : Computable₂ fun (p : ℕ × List Bool) (k : ℕ) => p.2.take k :=
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to_comp
    have hle : Computable₂ fun (p : ℕ × List Bool) (k : ℕ) =>
        !decide (p.1 ≤ (p.2.take k).length) :=
      (Primrec.dom_bool _).to_comp.comp ((Primrec.nat_le.decide.to_comp).comp
        (Computable.fst.comp Computable.fst) (Computable.list_length.comp ht))
    exact computable_list_all hr ((Primrec.dom_bool₂ _).to_comp.comp hle (hM.comp ht))
  · exact treeOf_isTree _ _ _ (List.prefix_append _ _) hT
  · rw [hMH ω]
    refine exists_congr fun i => ?_
    have := congrArg (ω ∈ ·) (C_treeOf fun s => !decide (i ≤ s.length) || M s)
    simp only [C, Set.mem_ofPred_eq, length_pref, eq_iff_iff] at this
    simp only [Bridge.spec_boolPrefix_eq]
    rw [this]
    refine forall_congr' fun t => ?_
    by_cases ht : i ≤ t <;> simp [ht]

#print axioms Bridge2b.uniformUnion_of_limit

end Bridge2b
