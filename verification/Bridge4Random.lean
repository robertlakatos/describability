import Bridge4Games

/-!
# Random questions: the law of the specification is the product measure

`IsIIDQuestionLaw μ ν` gives the probabilities of the initial segments, on any σ-algebra in which
these sets are measurable. Such a σ-algebra contains the product σ-algebra, and on the product
σ-algebra μ is the product measure of the repository. The σ-algebra on the single questions in the
specification plays no role.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace Bridge4

open Describability Describability.Interactive

/-- The sequences with a given initial segment. -/
def seg {Q : Type} {n : ℕ} (t : Fin n → Q) : Set (ℕ → Q) := {z | prefN z n = List.ofFn t}

/-- Membership, question by question. -/
theorem mem_seg {Q : Type} {n : ℕ} (t : Fin n → Q) (z : ℕ → Q) :
    z ∈ seg t ↔ ∀ i : Fin n, z i = t i := by
  rw [seg, Set.mem_ofPred_eq, prefN, List.ofFn_inj, funext_iff]

#print axioms Bridge4.mem_seg

/-- Two segments are disjoint, or one of them is contained in the other. -/
theorem isPiSystem_seg {Q : Type} :
    IsPiSystem {A : Set (ℕ → Q) | ∃ (n : ℕ) (t : Fin n → Q), A = seg t} := by
  rintro _ ⟨n, s, rfl⟩ _ ⟨m, t, rfl⟩ ⟨ω, hs, ht⟩
  rw [mem_seg] at hs ht
  rcases le_total n m with h | h
  · refine ⟨m, t, Set.inter_eq_right.2 fun z hz => ?_⟩
    rw [mem_seg] at hz ⊢
    intro i
    have h1 := hz (Fin.castLE h i)
    have h2 := ht (Fin.castLE h i)
    exact (h1.trans h2.symm).trans (hs i)
  · refine ⟨n, s, Set.inter_eq_left.2 fun z hz => ?_⟩
    rw [mem_seg] at hz ⊢
    intro i
    have h1 := hz (Fin.castLE h i)
    have h2 := hs (Fin.castLE h i)
    exact (h1.trans h2.symm).trans (ht i)

#print axioms Bridge4.isPiSystem_seg

/-- The segments generate the product σ-algebra. -/
theorem generateFrom_seg {Q : Type} [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Q)) =
      MeasurableSpace.generateFrom {A | ∃ (n : ℕ) (t : Fin n → Q), A = seg t} := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨T, -, rfl⟩
    have e : (fun z : ℕ → Q => z i) ⁻¹' T =
        ⋃ t ∈ {t : Fin (i + 1) → Q | t (Fin.last i) ∈ T}, seg t := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, mem_seg]
      constructor
      · intro h
        exact ⟨fun j => z j, by simpa using h, fun j => rfl⟩
      · rintro ⟨t, h1, h2⟩
        have := h2 (Fin.last i)
        rw [Fin.val_last] at this
        rwa [this]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun t _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨_, t, rfl⟩
  · rintro _ ⟨n, t, rfl⟩
    have e : seg t = ⋂ i : Fin n, (fun z : ℕ → Q => z i) ⁻¹' {t i} := by
      ext z; simp [mem_seg]
    rw [e]
    exact MeasurableSet.iInter fun i => measurable_pi_apply (i : ℕ) (measurableSet_singleton _)

#print axioms Bridge4.generateFrom_seg

/-- The product measure of a segment. -/
theorem drawn_seg {Q : Type} [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (ρ : Measure Q) [IsProbabilityMeasure ρ] {n : ℕ} (t : Fin n → Q) :
    Bell.drawn ρ (seg t) = ∏ i, ρ {t i} := by
  have h := Bell.drawn_box ρ n t MeasurableSet.univ
  rw [measure_univ, mul_one] at h
  rw [← h]
  congr 1
  ext z
  simp [mem_seg]

#print axioms Bridge4.drawn_seg

/-- “The rate after n rounds is at least c” is an event of the product σ-algebra. -/
theorem measurableSet_winRate {S Q : Type} [Finite Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (G : Bell.Game S Q) (M : List Q → S) (c : ℝ) (n : ℕ) :
    MeasurableSet {z : ℕ → Q | c ≤ Bell.winRate G M z n} := by
  have hp : Bell.OnPrefix n fun z : ℕ → Q => c ≤ Bell.winRate G M z n := by
    intro z z' hz
    simp only [Bell.winRate, Bell.hits]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [Bell.prefN_congr hz (Finset.mem_range.1 hi).le, hz i (Finset.mem_range.1 hi)]]
  exact measurableSet_setOfPred.2 hp.measurable

#print axioms Bridge4.measurableSet_winRate

/-- The bridge for the random questions. The law μ of the specification lives on a σ-algebra that
contains the product σ-algebra, it agrees there with the product measure of the repository, whose
weights are ν, and what has probability 1 for the product measure has probability 1 for μ. -/
theorem iid_law {Q : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace Q]
    [m' : MeasurableSpace (ℕ → Q)] (μ : Measure (ℕ → Q)) (ν : Q → ℝ) (h : IsIIDQuestionLaw μ ν) :
    ∃ (m : MeasurableSpace Q) (_ : MeasurableSingletonClass Q) (ρ : Measure Q)
      (_ : IsProbabilityMeasure ρ), Bell.wt ρ = ν ∧
      (∀ S : Set (ℕ → Q), MeasurableSet[MeasurableSpace.pi] S → μ S = Bell.drawn ρ S) ∧
      ∀ P : (ℕ → Q) → Prop, (∀ᵐ z ∂(Bell.drawn ρ), P z) → μ {z | P z} = 1 := by
  obtain ⟨hp, ⟨h0, h1⟩, hc⟩ := h
  have hset : ∀ n (t : Fin n → Q), {z : ℕ → Q | questionSeqPrefix z n = List.ofFn t} = seg t :=
    fun n t => by ext z; simp only [questionSeqPrefix_eq]; rfl
  simp only [hset] at hc
  refine ⟨⊤, @MeasurableSingletonClass.mk _ ⊤ fun _ => trivial, ?_⟩
  let : MeasurableSpace Q := ⊤
  have : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, hw⟩ := Bell.exists_measure h0 h1
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℕ → Q)) ≤ m' := by
    rw [generateFrom_seg]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, t, rfl⟩
    exact (hc n t).1
  have hq : ∀ q, ρ {q} = ENNReal.ofReal (ν q) := fun q => by
    rw [← hw, Bell.wt, ofReal_measureReal]
  have hsm : ∀ n (t : Fin n → Q), MeasurableSet[MeasurableSpace.pi] (seg t) := fun n t => by
    rw [generateFrom_seg]
    exact MeasurableSpace.measurableSet_generateFrom ⟨n, t, rfl⟩
  have htp : @IsProbabilityMeasure _ MeasurableSpace.pi (μ.trim hle) :=
    ⟨by rw [trim_measurableSet_eq hle MeasurableSet.univ, measure_univ]⟩
  have key : μ.trim hle = Bell.drawn ρ := by
    refine @ext_of_generate_finite _ MeasurableSpace.pi _ _ _ generateFrom_seg isPiSystem_seg
      inferInstance ?_ ?_
    · rintro _ ⟨n, t, rfl⟩
      rw [trim_measurableSet_eq hle (hsm n t), (hc n t).2, drawn_seg]
      simp only [hq]
    · rw [@measure_univ _ _ _ htp, measure_univ]
  have hS : ∀ S : Set (ℕ → Q), MeasurableSet[MeasurableSpace.pi] S → μ S = Bell.drawn ρ S :=
    fun S hS => by rw [← key, trim_measurableSet_eq hle hS]
  refine ⟨ρ, hρ, hw, hS, fun P hP => ?_⟩
  obtain ⟨t, ht, htm, h0⟩ :=
    @exists_measurable_superset_of_null _ MeasurableSpace.pi _ _ (ae_iff.1 hP)
  have hn : μ {z | ¬ P z} = 0 := measure_mono_null ht ((hS t htm).trans h0)
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ ≤ μ ({z | P z} ∪ {z | ¬ P z}) := measure_mono fun z _ => em (P z)
    _ ≤ μ {z | P z} + μ {z | ¬ P z} := measure_union_le _ _
    _ = μ {z | P z} := by rw [hn, add_zero]

#print axioms Bridge4.iid_law

end Bridge4
