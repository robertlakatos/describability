import Describability.Remarks

/-!
# Lemma 11 and rows H1–H3 of Proposition 12 for an arbitrary computable Π₁ enumeration

The paper speaks of "a fixed computable enumeration of the Π₁ sentences" (ψₙ). `Lemma11.lean`
and `Prop12H2.lean` use a concrete enumeration (`psi`, indexing by formula codes).
Here we show that the results hold for **any** computable enumeration ψ' : ℕ → Formula
every member of which is a Π₁ sentence (¬∃¬δ, δ Δ₀, with at most one free
variable), and which enumerates every such sentence (repetitions are allowed).

* `Pi1Enum.R`: a primitive recursive counterexample relation with `Tset R = T'` (the indices of
  the true ψ'ₙ) – with this the abstract model of `Prop12.lean` gets exactly the set T of the paper;
* `Pi1Enum.lemma11a`, `Pi1Enum.lemma11b`: Lemma 11;
* `Pi1Enum.prop12_H1`, `prop12_H2`, `prop12_H3`: rows H1–H3 of Proposition 12 with all four
  columns.

Furthermore `pi1_block`: blocks of quantifiers ∀x₁ … ∀xₖ δ can be contracted into a single ∀, so
the single-quantifier Π₁ form used here is not narrower than the usual one; `psiEnum`: the
concrete enumeration `psi` is also such an enumeration.
-/

namespace Describability

open Formula CantorSpace

/-! ## General diagonal lemma (for the fourth column of row H2) -/

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem computable_pref₂ {ω : ℕ → Cantor} (hω : Computable₂ ω) :
    Computable₂ fun (e t : ℕ) => pref (ω e) t := by
  have h1 : Computable fun q : (ℕ × ℕ) × (ℕ × List Bool) => q.2.2 :=
    Computable.snd.comp Computable.snd
  have h2 : Computable fun q : (ℕ × ℕ) × (ℕ × List Bool) => ω q.1.1 q.2.1 :=
    hω.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have h : Computable₂ fun (p : ℕ × ℕ) (q : ℕ × List Bool) => q.2 ++ [ω p.1 q.1] :=
    Computable.list_concat.comp h1 h2
  exact (Computable.nat_rec Computable.snd (Computable.const []) h).of_eq
    fun p => (prefN_eq_rec (ω p.1) p.2).symm

#print axioms Describability.computable_pref₂

/-- General diagonal lemma: if a member of a computable family e ↦ ω_e is in H exactly when φ_e
is total, then H is not even verifiable in the limit effectively. (The abstract core of the proof
of `H2_not_effLimitVerifiable` in `Prop12H2.lean`; no separate counterpart in the paper,
where the paper refers to the Π⁰₂-completeness of Tot.) -/
theorem not_effLimitVerifiable_of_tot (H : Set Cantor) (ω : ℕ → Cantor) (hω : Computable₂ ω)
    (hH : ∀ e, ω e ∈ H ↔ ∀ x, ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom) :
    ¬ EffLimitVerifiable H := by
  rintro ⟨M, hM, hiff⟩
  have hpref := computable_pref₂ hω
  have hg : Computable₂ fun (a : Nat.Partrec.Code × ℕ) (t : ℕ) =>
      (decide (a.2 < t) && !M (pref (ω (Encodable.encode a.1)) t)) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
      ((Primrec.dom_bool (fun a : Bool => !a)).to_comp.comp (hM.comp (hpref.comp
        (Computable.encode.comp (Computable.fst.comp Computable.fst)) Computable.snd)))
  have hf := Partrec.rfind (p := fun (a : Nat.Partrec.Code × ℕ) t =>
    Part.some (decide (a.2 < t) && !M (pref (ω (Encodable.encode a.1)) t))) hg.partrec.to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ (f := fun c x => Nat.rfind fun t =>
    Part.some (decide (x < t) && !M (pref (ω (Encodable.encode c)) t))) hf
  have hdom : ∀ x, (c.eval x).Dom ↔ ∃ t, x < t ∧ M (pref (ω (Encodable.encode c)) t) = false := by
    intro x
    rw [hc]
    refine Nat.rfind_dom.trans ⟨?_, ?_⟩
    · rintro ⟨t, ht, -⟩
      rw [Part.mem_some_iff] at ht
      exact ⟨t, by simpa [eq_comm (a := true)] using ht⟩
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, by simp [h1, h2], fun _ => trivial⟩
  have key := hiff (ω (Encodable.encode c))
  rw [hH, Denumerable.ofNat_encode] at key
  simp only [hdom] at key
  by_cases h : ∃ s, ∀ t ≥ s, M (pref (ω (Encodable.encode c)) t) = true
  · obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht, hft⟩ := key.2 ⟨s, hs⟩ s
    rw [hs t (by omega)] at hft
    exact Bool.noConfusion hft
  · apply h
    apply key.1
    intro x
    by_contra hx
    push Not at hx
    exact h ⟨x + 1, fun t ht => by
      cases hMt : M (pref (ω (Encodable.encode c)) t) with
      | true => rfl
      | false => exact absurd hMt (by simp [hx t (by omega)])⟩

#print axioms Describability.not_effLimitVerifiable_of_tot

/-! ## Π₁ sentences and their enumerations -/

/-- θ is a Π₁ sentence: θ = ∀x δ(x) (in the form ¬∃¬δ), where δ is Δ₀ and at most the variable
with index 0 is free. -/
def IsPi1 (θ : Formula) : Prop :=
  ∃ δ, IsD0 δ ∧ δ.ClosedBelow 1 ∧ θ = .neg (.ex (.neg δ))

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem isPi1_psi (n : ℕ) : IsPi1 (psi n) := ⟨delta n, (delta_good n).1, (delta_good n).2, rfl⟩

#print axioms Describability.isPi1_psi

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem IsPi1.closed {θ : Formula} (h : IsPi1 θ) : θ.ClosedBelow 0 := by
  obtain ⟨δ, -, hc, rfl⟩ := h
  exact hc

#print axioms Describability.IsPi1.closed

/-! ## Contraction of quantifier blocks

Here a Π₁ sentence has the form ∀x δ(x) (a single ∀). The usual definition also allows a block
∀x₁ … ∀xₖ δ; as shown below, every such sentence is equivalent to a single-quantifier Π₁ sentence:
∀x₁ … ∀xₖ δ ⇔ ∀x (∀x₁ ≤ x … ∀xₖ ≤ x δ), where the inner part is Δ₀. -/

/-- k-fold universal quantifier (in the form ¬∃ⁿ¬). -/
def allN (k : ℕ) (φ : Formula) : Formula := .neg (exN k (.neg φ))

-- Auxiliary lemma for quantifier-block contraction; no separate counterpart in the paper (formalization tool).
theorem sat_allN (k : ℕ) (φ : Formula) (ρ : ℕ → ℕ) :
    Sat ρ (allN k φ) ↔ ∀ w : Fin k → ℕ, Sat (prep k w ρ) φ := by
  simp only [allN, sat_neg, Formula.sat_exN, not_exists, not_not]

#print axioms Describability.sat_allN

/-- Bounded ∀: ∀y < S(var j) φ, i.e. ¬∃y (y < S(var j) ∧ ¬φ); under the binder the bound is the
variable with index j (j ≥ 1). -/
def ballB (j : ℕ) (φ : Formula) : Formula :=
  .neg (.ex (.and (.lt (.var 0) (.succ (.var j))) (.neg φ)))

/-- k nested bounded ∀s; each has the same outer variable (the one of depth d) as its bound. -/
def ballsB : ℕ → ℕ → Formula → Formula
  | _, 0, δ => δ
  | d, k + 1, δ => ballB (d + 1) (ballsB (d + 1) k δ)

-- Auxiliary lemma for quantifier-block contraction; no separate counterpart in the paper (formalization tool).
theorem isD0_ballsB {δ : Formula} (h : IsD0 δ) : ∀ k d, IsD0 (ballsB d k δ)
  | 0, _ => h
  | k + 1, d => .neg (.bex (t := .succ (.var (d + 1))) (Nat.succ_ne_zero d) (.neg (isD0_ballsB h k (d + 1))))

#print axioms Describability.isD0_ballsB

-- Auxiliary lemma for quantifier-block contraction; no separate counterpart in the paper (formalization tool).
theorem closedBelow_ballsB {δ : Formula} : ∀ k d, δ.ClosedBelow (d + 1 + k) →
    (ballsB d k δ).ClosedBelow (d + 1)
  | 0, _, h => h
  | k + 1, d, h => by
    simp only [ballsB, ballB, cb_neg, cb_ex, cb_and, cb_lt, cbT_var, cbT_succ]
    exact ⟨⟨by omega, by omega⟩, closedBelow_ballsB k (d + 1) (by rwa [show d + 1 + 1 + k = d + 1 + (k + 1) by omega])⟩

#print axioms Describability.closedBelow_ballsB

-- Auxiliary lemma for quantifier-block contraction; no separate counterpart in the paper (formalization tool).
theorem sat_ballsB (δ : Formula) : ∀ (k d : ℕ) (ρ : ℕ → ℕ), Sat ρ (ballsB d k δ) ↔
    ∀ w : Fin k → ℕ, (∀ i, w i ≤ ρ d) → Sat (prep k w ρ) δ
  | 0, d, ρ => by
    have hp : ∀ w : Fin 0 → ℕ, prep 0 w ρ = ρ := fun w => funext fun i => by simp [prep]
    simp only [ballsB, hp]
    exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => i.elim0)⟩
  | k + 1, d, ρ => by
    simp only [ballsB, ballB, sat_neg, sat_ex, sat_and, sat_lt, Term.eval, not_exists, not_and,
      not_not]
    have hs : ∀ a, scons a ρ (d + 1) = ρ d := fun _ => rfl
    have hs0 : ∀ a, scons a ρ 0 = a := fun _ => rfl
    simp only [hs, hs0, sat_ballsB δ k (d + 1), prep_scons]
    constructor
    · intro h v hv
      have := h (v (Fin.last k)) (Nat.lt_succ_of_le (hv _)) (Fin.init v) (fun i => hv _)
      rwa [Fin.snoc_init_self] at this
    · intro h a ha w hw
      refine h _ fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; omega
      · rw [Fin.snoc_castSucc]; exact hw j

#print axioms Describability.sat_ballsB

/-- Contraction of quantifier blocks: every sentence ∀x₁ … ∀xₖ δ (δ Δ₀, with at most x₁, …, xₖ
free in it) is equivalent to a single-quantifier Π₁ sentence ∀x δ'(x) (δ' Δ₀, at most x free).
Hence the single-quantifier form of Π₁ sentences used here is not narrower than the usual one. -/
theorem pi1_block {k : ℕ} {δ : Formula} (hd : IsD0 δ) (hc : δ.ClosedBelow k) :
    ∃ δ', IsD0 δ' ∧ δ'.ClosedBelow 1 ∧ (Sat ρ₀ (allN k δ) ↔ Sat ρ₀ (.neg (.ex (.neg δ')))) := by
  refine ⟨ballsB 0 k δ, isD0_ballsB hd k 0,
    closedBelow_ballsB k 0 (closedBelow_mono hc (by omega)), ?_⟩
  have hcongr : ∀ (w : Fin k → ℕ) (x : ℕ), Sat (prep k w (scons x ρ₀)) δ ↔ Sat (prep k w ρ₀) δ :=
    fun w x => Formula.sat_congr hc fun i hi => by simp [prep, hi]
  simp only [sat_allN, sat_neg, sat_ex, not_exists, not_not, sat_ballsB δ k 0, hcongr]
  constructor
  · intro h x w _; exact h w
  · intro h w
    refine h (∑ i, w i) w fun i => ?_
    show w i ≤ ∑ j, w j
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)

#print axioms Describability.pi1_block

/-- A computable enumeration of the Π₁ sentences in the sense of the paper: it is computable,
every member is a Π₁ sentence, and every Π₁ sentence occurs in it (repetition allowed). -/
structure Pi1Enum where
  /-- ψ'ₙ. -/
  φ : ℕ → Formula
  /-- The enumeration is computable. -/
  computable : Computable φ
  /-- Every member is a Π₁ sentence. -/
  pi1 : ∀ n, IsPi1 (φ n)
  /-- Every Π₁ sentence occurs. -/
  onto : ∀ θ, IsPi1 θ → ∃ n, φ n = θ

/-- Our concrete enumeration (`psi`) is an enumeration in the above sense. -/
def psiEnum : Pi1Enum where
  φ := psi
  computable := (primrec_neg.comp (primrec_ex.comp (primrec_neg.comp primrec_delta))).to_comp
  pi1 := isPi1_psi
  onto := by
    rintro θ ⟨δ, hd, hc, rfl⟩
    exact ⟨enc δ, psi_enc hd hc⟩

/-- ¬∃¬δ ↦ δ. -/
def strip (θ : Formula) : Formula := c1 (c1 (c1 θ))

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem primrec_strip : Primrec strip := primrec_c1.comp (primrec_c1.comp primrec_c1)

#print axioms Describability.primrec_strip

namespace Pi1Enum

variable (E : Pi1Enum)

/-- T' = the indices of the true sentences ψ'ₙ. -/
def T : Set ℕ := {n | Sat ρ₀ (E.φ n)}

/-- The index of ψ'ₙ in the concrete enumeration `psi`. -/
def idx (n : ℕ) : ℕ := enc (strip (E.φ n))

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem psi_idx (n : ℕ) : psi (E.idx n) = E.φ n := by
  obtain ⟨δ, hd, hc, h⟩ := E.pi1 n
  simp only [idx, h, strip, c1_neg, c1_ex]
  exact psi_enc hd hc

#print axioms Describability.Pi1Enum.psi_idx

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem computable_idx : Computable E.idx :=
  (primrec_enc.comp primrec_strip).to_comp.comp E.computable

#print axioms Describability.Pi1Enum.computable_idx

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem exists_code_idx : ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = Part.some (E.idx n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 E.computable_idx.partrec)
  exact ⟨c, fun n => by rw [hc]; rfl⟩

#print axioms Describability.Pi1Enum.exists_code_idx

/-- A fixed program computing the function idx. -/
noncomputable def cIdx : Nat.Partrec.Code := Classical.choose E.exists_code_idx

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem cIdx_spec (n : ℕ) : E.cIdx.eval n = Part.some (E.idx n) :=
  Classical.choose_spec E.exists_code_idx n

#print axioms Describability.Pi1Enum.cIdx_spec

/-- The counterexample relation: R(n, ⟨s, x⟩) is true if the computation of idx(n) yields m within
s steps, and x is a counterexample to ψₘ. Primitive recursive. -/
noncomputable def R (n p : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln p.unpair.1 E.cIdx n).elim false fun m => Rpi m p.unpair.2

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem primrec_R : Primrec₂ E.R := by
  have hev : Primrec fun q : ℕ × ℕ => Nat.Partrec.Code.evaln q.2.unpair.1 E.cIdx q.1 :=
    Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const E.cIdx)) Primrec.fst)
  have hg : Primrec₂ fun (q : ℕ × ℕ) (m : ℕ) => Rpi m q.2.unpair.2 :=
    primrec_Rpi.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
  refine (Primrec.option_casesOn hev (Primrec.const false) hg).of_eq fun q => ?_
  simp only [R]
  cases Nat.Partrec.Code.evaln q.2.unpair.1 E.cIdx q.1 <;> rfl

#print axioms Describability.Pi1Enum.primrec_R

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem evaln_cIdx {s n m : ℕ} (h : m ∈ Nat.Partrec.Code.evaln s E.cIdx n) : m = E.idx n := by
  have := Nat.Partrec.Code.evaln_sound h
  rw [E.cIdx_spec n] at this
  exact Part.mem_some_iff.1 this

#print axioms Describability.Pi1Enum.evaln_cIdx

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem mem_Tset_R_iff (n : ℕ) : n ∈ Tset E.R ↔ E.idx n ∈ Tset Rpi := by
  simp only [Tset, Set.mem_ofPred_eq]
  constructor
  · intro h x
    have hin : E.idx n ∈ E.cIdx.eval n := by
      rw [E.cIdx_spec n]; exact Part.mem_some _
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hin
    have := h (Nat.pair s x)
    simp only [R, Nat.unpair_pair] at this
    rw [Option.mem_def.1 hs] at this
    exact this
  · intro h p
    simp only [R]
    cases hs : Nat.Partrec.Code.evaln p.unpair.1 E.cIdx n with
    | none => rfl
    | some m =>
      rw [E.evaln_cIdx (Option.mem_def.2 hs)]
      exact h _

#print axioms Describability.Pi1Enum.mem_Tset_R_iff

/-- The abstract set T of `Prop12.lean`, with R, is exactly the set T' of the paper: the indices
of the true sentences ψ'ₙ. -/
theorem Tset_R : Tset E.R = E.T := by
  ext n
  rw [E.mem_Tset_R_iff, mem_Tset_iff, E.psi_idx]
  rfl

#print axioms Describability.Pi1Enum.Tset_R

/-- Looking up the `psi` indices in the enumeration ψ' (total because of `onto`). -/
theorem exists_back (m : ℕ) : ∃ n, E.φ n = psi m := E.onto _ (isPi1_psi m)

#print axioms Describability.Pi1Enum.exists_back

/-- back(m): the least n with ψ'ₙ = ψₘ. -/
noncomputable def back (m : ℕ) : ℕ := Nat.find (E.exists_back m)

-- Auxiliary lemma for Lemma 11; no separate counterpart in the paper (formalization tool).
theorem computable_back : Computable E.back := by
  have hp : Computable₂ fun (m n : ℕ) => decide (enc (E.φ n) = enc (psi m)) :=
    Primrec.eq.decide.to_comp.comp ((primrec_enc.to_comp.comp E.computable).comp Computable.snd)
      ((primrec_enc.comp (primrec_neg.comp (primrec_ex.comp (primrec_neg.comp primrec_delta)))).to_comp.comp
        Computable.fst)
  have hf := Partrec.rfind (p := fun (m n : ℕ) => Part.some (decide (enc (E.φ n) = enc (psi m))))
    hp.partrec.to₂
  refine hf.of_eq fun m => ?_
  classical
  have key : ∀ n, decide (enc (E.φ n) = enc (psi m)) = decide (E.φ n = psi m) := fun n => by
    congr 1
    exact propext ⟨fun h => by rw [← dec_enc (E.φ n), h, dec_enc], fun h => by rw [h]⟩
  apply Part.eq_some_iff.2
  refine Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_true_iff]
    exact Nat.find_spec (E.exists_back m)
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min (E.exists_back m) hk

#print axioms Describability.Pi1Enum.computable_back

/-- In the paper: Lemma 11, first statement, for an arbitrary computable Π₁ enumeration: the set
T' of indices of the true sentences ψ'ₙ is not decidable. Deviation: none; the proof follows from
`lemma11a`, obtained for the concrete enumeration, by a computable reduction (back). -/
theorem lemma11a : ¬ ComputablePred (· ∈ E.T) := by
  rintro ⟨_, hT⟩
  apply Describability.lemma11a
  classical
  refine ⟨inferInstance, (hT.comp E.computable_back).of_eq fun m => ?_⟩
  have : E.back m ∈ E.T ↔ m ∈ Tset Rpi := by
    rw [mem_Tset_iff, ← Nat.find_spec (E.exists_back m)]
    rfl
  simp only [this]

#print axioms Describability.Pi1Enum.lemma11a

/-- In the paper: Lemma 11, second statement, for an arbitrary computable Π₁ enumeration: ψ'ₙ
is false exactly when it has a primitive recursively checkable finite witness (R(n, w) = 1). -/
theorem lemma11b (n : ℕ) : ¬ Sat ρ₀ (E.φ n) ↔ ∃ w, E.R n w = true := by
  have : n ∈ Tset E.R ↔ Sat ρ₀ (E.φ n) := by rw [E.Tset_R]; rfl
  rw [← this]
  simp [Tset]

#print axioms Describability.Pi1Enum.lemma11b

/-! ## Rows H1–H3 of Proposition 12 -/

/-- H1 in the language of the enumeration: ω says 1 only for true ψ'ₙ. -/
theorem mem_H1_iff (ω : Cantor) : ω ∈ H1 E.R ↔ ∀ n, ω n = true → Sat ρ₀ (E.φ n) := by
  simp only [H1, Set.mem_ofPred_eq, E.Tset_R]; rfl

#print axioms Describability.Pi1Enum.mem_H1_iff

/-- H2 in the language of the enumeration: ω says 1 for every true ψ'ₙ. -/
theorem mem_H2_iff (ω : Cantor) : ω ∈ H2 E.R ↔ ∀ n, Sat ρ₀ (E.φ n) → ω n = true := by
  simp only [H2, Set.mem_ofPred_eq, E.Tset_R]; rfl

#print axioms Describability.Pi1Enum.mem_H2_iff

/-- H3 in the language of the enumeration: the characteristic function of T'. -/
theorem mem_H3_iff (ω : Cantor) : ω ∈ H3 E.R ↔ ∀ n, (ω n = true ↔ Sat ρ₀ (E.φ n)) := by
  have hT : ∀ n, n ∈ Tset E.R ↔ Sat ρ₀ (E.φ n) := fun n => by rw [E.Tset_R]; rfl
  simp only [H3, Set.mem_singleton_iff]
  constructor
  · rintro rfl n; simp [chiT, hT]
  · intro h; funext n
    cases hω : ω n <;> simp [chiT, hT, ← h n, hω]

#print axioms Describability.Pi1Enum.mem_H3_iff

/-- In the paper: Proposition 12, row H1, for an arbitrary computable Π₁ enumeration. -/
theorem prop12_H1 :
    ¬ ExcludesMachines (H1 E.R) ∧ EffSurelyRefutable (H1 E.R) ∧
      EffLimitRefutable (H1 E.R) ∧ EffLimitVerifiable (H1 E.R) :=
  CantorSpace.prop12_H1 E.R E.primrec_R

#print axioms Describability.Pi1Enum.prop12_H1

/-- In the paper: Proposition 12, row H3, for an arbitrary computable Π₁ enumeration. -/
theorem prop12_H3 :
    ExcludesMachines (H3 E.R) ∧ ¬ EffSurelyRefutable (H3 E.R) ∧
      EffLimitRefutable (H3 E.R) ∧ ¬ EffLimitVerifiable (H3 E.R) :=
  CantorSpace.prop12_H3 E.R E.primrec_R (by rw [E.Tset_R]; exact E.lemma11a)

#print axioms Describability.Pi1Enum.prop12_H3

/-- ω'_e: 0 exactly at those n for which ψ'ₙ = ψ_{e,x} for some x. -/
noncomputable def ωE' (e n : ℕ) : Bool :=
  !orL ((List.range (enc (E.φ n) + 1)).map fun x => decide (enc (E.φ n) = enc (psi (codeEX e x))))

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem goodB_codeEX (e x : ℕ) : goodB (codeEX e x) = true := by
  obtain ⟨hD, hc, -⟩ := haltD_spec
  simp only [codeEX, goodB, dec_enc, Bool.and_eq_true, d0b_iff, Formula.cb_iff]
  exact ⟨.and (.eq _ _) ((IsD0.neg hD).inst 1 _),
    ⟨Term.closedBelow_numeral _ _, Term.closedBelow_numeral _ _⟩, closedBelow_inst (k := 1) _ hc⟩

#print axioms Describability.Pi1Enum.goodB_codeEX

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem le_enc_psi_codeEX (e x : ℕ) : x ≤ enc (psi (codeEX e x)) := by
  have h1 := le_codeEX e x
  have h2 : enc (delta (codeEX e x)) = codeEX e x := by
    simp only [delta, goodB_codeEX, Bool.cond_true, enc_dec]
  simp only [psi, enc]
  omega

#print axioms Describability.Pi1Enum.le_enc_psi_codeEX

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem ωE'_false_iff (e n : ℕ) : E.ωE' e n = false ↔ ∃ x, E.φ n = psi (codeEX e x) := by
  have hinj : ∀ a b : Formula, enc a = enc b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← dec_enc a, h, dec_enc], fun h => by rw [h]⟩
  simp only [ωE', Bool.not_eq_false', orL_iff, List.mem_map, List.mem_range, decide_eq_true_eq,
    hinj]
  constructor
  · rintro ⟨x, -, h⟩; exact ⟨x, h⟩
  · rintro ⟨x, h⟩
    refine ⟨x, Nat.lt_succ_of_le ?_, h⟩
    rw [h]; exact le_enc_psi_codeEX e x

#print axioms Describability.Pi1Enum.ωE'_false_iff

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem computable_ωE' : Computable₂ E.ωE' := by
  have hG : Primrec₂ fun (e k : ℕ) =>
      !orL ((List.range (k + 1)).map fun x => decide (k = enc (psi (codeEX e x)))) := by
    have hpsi : Primrec fun n => enc (psi n) :=
      primrec_enc.comp (primrec_neg.comp (primrec_ex.comp (primrec_neg.comp primrec_delta)))
    exact Primrec.not.comp (primrec_orL.comp (Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst)
        (hpsi.comp (primrec_codeEX.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).to₂))
  have hK : Computable fun n => enc (E.φ n) := primrec_enc.to_comp.comp E.computable
  exact (hG.to_comp.comp Computable.fst (hK.comp Computable.snd) :)

#print axioms Describability.Pi1Enum.computable_ωE'

-- Auxiliary lemma for row H2 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem ωE'_mem_H2 (e : ℕ) : E.ωE' e ∈ H2 E.R ↔
    ∀ x, ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom := by
  rw [mem_H2_iff]
  constructor
  · intro h x
    by_contra hx
    obtain ⟨n, hn⟩ := E.onto _ (isPi1_psi (codeEX e x))
    have hsat : Sat ρ₀ (E.φ n) := by rw [hn, ← mem_Tset_iff]; exact (codeEX_mem_T e x).2 hx
    have := h n hsat
    rw [(E.ωE'_false_iff e n).2 ⟨x, hn⟩] at this
    exact Bool.noConfusion this
  · intro h n hn
    cases hω : E.ωE' e n with
    | true => rfl
    | false =>
      obtain ⟨x, hx⟩ := (E.ωE'_false_iff e n).1 hω
      rw [hx, ← mem_Tset_iff] at hn
      exact absurd (h x) ((codeEX_mem_T e x).1 hn)

#print axioms Describability.Pi1Enum.ωE'_mem_H2

/-- In the paper: Proposition 12, row H2, for an arbitrary computable Π₁ enumeration, all four
columns: H2 does not exclude all machines, is not effectively surely refutable, is refutable in
the limit, and is not verifiable in the limit. -/
theorem prop12_H2 :
    ¬ ExcludesMachines (H2 E.R) ∧ ¬ EffSurelyRefutable (H2 E.R) ∧
      EffLimitRefutable (H2 E.R) ∧ ¬ EffLimitVerifiable (H2 E.R) :=
  ⟨H2_not_excludes E.R, H2_not_effSurelyRefutable E.R E.primrec_R (by rw [E.Tset_R]; exact E.lemma11a),
    H2_effLimitRefutable E.R E.primrec_R,
    not_effLimitVerifiable_of_tot _ E.ωE' E.computable_ωE' E.ωE'_mem_H2⟩

#print axioms Describability.Pi1Enum.prop12_H2

/-- The truth of every sentence of the form ∀x₁ … ∀xₖ δ agrees with that of some member of the
enumeration. -/
theorem exists_index_block {k : ℕ} {δ : Formula} (hd : IsD0 δ) (hc : δ.ClosedBelow k) :
    ∃ n, (Sat ρ₀ (allN k δ) ↔ Sat ρ₀ (E.φ n)) := by
  obtain ⟨δ', hd', hc', h⟩ := pi1_block hd hc
  obtain ⟨n, hn⟩ := E.onto _ ⟨δ', hd', hc', rfl⟩
  exact ⟨n, by rw [hn]; exact h⟩

#print axioms Describability.Pi1Enum.exists_index_block

end Pi1Enum

end Describability
