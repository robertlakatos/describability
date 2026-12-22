import Describability.Background

/-!
# Lemma 8 and Theorem 9 for an arbitrary finite answer alphabet

In the paper: the remark after Corollary 10 ("the role of the answer format"): "The proof of
Lemma 8 only uses that the tree is finitely branching … Lemma 8 and Theorem 9 therefore hold
without change for any finite answer alphabet."

**Formalization.** The alphabet with k elements is `Fin k`. The proof does not repeat the binary
case but reduces to it by a computable encoding: the n-th letter of the sequence y ∈ (Fin k)^ℕ is
written into the bit block [n·k, (n+1)·k) in "one-hot" form (a single 1 bit, at the position of the
letter). This encoding is injective, its image is Π⁰₁ (exactly one 1 in every block), and it can be
computably decoded from initial segments to initial segments. Hence
* the image of a Π⁰₁ class is Π⁰₁, the image of an isolated point is isolated (`lemma8_fin`);
* the image of an effectively verifiable-in-the-limit / surely refutable hypothesis is again such,
  and excluding machines and cardinality are preserved (`thm9_limit_fin`, `thm9_refutable_fin`).
-/

namespace Describability

open Set CantorSpace

namespace Alphabet

variable {k : ℕ}

/-! ## Encoding and decoding -/

/-- The encoded bit sequence: the i-th bit is 1 iff the (i / k)-th letter is exactly i % k. -/
def encS (y : ℕ → Fin k) : Cantor := fun i => decide ((y (i / k)).val = i % k)

/-- The position of the first 1 bit of the j-th block (k if there is none). -/
def bv (σ : List Bool) (j : ℕ) : ℕ :=
  ((List.range k).map fun r => σ.getD (j * k + r) false).findIdx id

/-- The j-th block is well-formed: it contains exactly one 1 bit. -/
def bok (σ : List Bool) (j : ℕ) : Bool :=
  decide (bv (k := k) σ j < k) &&
    (List.range k).all fun r => (σ.getD (j * k + r) false == decide (r = bv (k := k) σ j))

/-- Every complete block of the observed segment is well-formed. -/
def valid (σ : List Bool) : Bool := (List.range (σ.length / k)).all (bok (k := k) σ)

/-- Converting a number into a letter (modulo k). -/
def toFin (hk : 0 < k) (m : ℕ) : Fin k := ⟨m % k, Nat.mod_lt _ hk⟩

/-- Decoding the complete blocks of the observed segment. -/
def decL (hk : 0 < k) (σ : List Bool) : List (Fin k) :=
  (List.range (σ.length / k)).map fun j => toFin hk (bv (k := k) σ j)

/-- The first 1 bit of the j-th block of an infinite sequence. -/
def bvω (ω : Cantor) (j : ℕ) : ℕ := ((List.range k).map fun r => ω (j * k + r)).findIdx id

/-- The j-th block of an infinite sequence is well-formed. -/
def bokω (ω : Cantor) (j : ℕ) : Bool :=
  decide (bvω (k := k) ω j < k) &&
    (List.range k).all fun r => (ω (j * k + r) == decide (r = bvω (k := k) ω j))

/-- Decoding the infinite sequence. -/
def decS (hk : 0 < k) (ω : Cantor) : ℕ → Fin k := fun n => toFin hk (bvω (k := k) ω n)

/-! ## Relating segments and infinite sequences -/

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem bv_pref (ω : Cantor) {j t : ℕ} (h : (j + 1) * k ≤ t) :
    bv (k := k) (pref ω t) j = bvω (k := k) ω j := by
  unfold bv bvω
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  exact getD_pref ω (by rw [Nat.add_mul] at h; omega)

#print axioms Describability.Alphabet.bv_pref

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem bok_pref (ω : Cantor) {j t : ℕ} (h : (j + 1) * k ≤ t) :
    bok (k := k) (pref ω t) j = bokω (k := k) ω j := by
  unfold bok bokω
  rw [bv_pref ω h, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine and_congr Iff.rfl (forall_congr' fun r => imp_congr_right fun hr => ?_)
  rw [getD_pref ω (by rw [Nat.add_mul] at h; omega)]

#print axioms Describability.Alphabet.bok_pref

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem succ_mul_le_of_lt_div (hk : 0 < k) {j t : ℕ} (h : j < t / k) : (j + 1) * k ≤ t :=
  (Nat.le_div_iff_mul_le hk).1 h

#print axioms Describability.Alphabet.succ_mul_le_of_lt_div

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem length_pref' (ω : Cantor) (t : ℕ) : (pref ω t).length = t := by simp [pref]

#print axioms Describability.Alphabet.length_pref'

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem valid_pref_iff (hk : 0 < k) (ω : Cantor) (t : ℕ) :
    valid (k := k) (pref ω t) = true ↔ ∀ j < t / k, bokω (k := k) ω j = true := by
  simp only [valid, List.all_eq_true, List.mem_range, length_pref']
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [bok_pref ω (succ_mul_le_of_lt_div hk hj)]

#print axioms Describability.Alphabet.valid_pref_iff

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem decL_pref (hk : 0 < k) (ω : Cantor) (t : ℕ) :
    decL hk (pref ω t) = prefN (decS hk ω) (t / k) := by
  apply List.ext_getElem (by simp [decL, length_pref', length_prefN])
  intro j h1 h2
  simp only [decL, length_pref', List.getElem_map, List.getElem_range, getElem_prefN, decS]
  have hj : j < t / k := by simpa [decL, length_pref'] using h1
  rw [bv_pref ω (succ_mul_le_of_lt_div hk hj)]

#print axioms Describability.Alphabet.decL_pref

/-! ## Properties of the encoded sequence -/

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem encS_block (hk : 0 < k) (y : ℕ → Fin k) (j : ℕ) {r : ℕ} (hr : r < k) :
    encS y (j * k + r) = decide ((y j).val = r) := by
  have h1 : (j * k + r) / k = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (j * k + r) % k = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  simp [encS, h1, h2]

#print axioms Describability.Alphabet.encS_block

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem findIdx_onehot {v : ℕ} (hv : v < k) :
    ((List.range k).map fun r => decide (v = r)).findIdx id = v := by
  rw [List.findIdx_eq (by simpa using hv)]
  simp only [List.getElem_map, List.getElem_range, id, decide_true, true_and]
  intro j hj
  simp only [decide_eq_false_iff_not]
  omega

#print axioms Describability.Alphabet.findIdx_onehot

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem bvω_encS (hk : 0 < k) (y : ℕ → Fin k) (j : ℕ) : bvω (k := k) (encS y) j = (y j).val := by
  unfold bvω
  rw [List.map_congr_left (fun r hr => encS_block hk y j (List.mem_range.1 hr))]
  exact findIdx_onehot (y j).isLt

#print axioms Describability.Alphabet.bvω_encS

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem bokω_encS (hk : 0 < k) (y : ℕ → Fin k) (j : ℕ) : bokω (k := k) (encS y) j = true := by
  simp only [bokω, bvω_encS hk, (y j).isLt, decide_true, Bool.true_and, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  intro r hr
  rw [encS_block hk y j hr]
  simp [eq_comm]

#print axioms Describability.Alphabet.bokω_encS

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem decS_encS (hk : 0 < k) (y : ℕ → Fin k) : decS hk (encS y) = y := by
  funext n
  apply Fin.ext
  simp [decS, toFin, bvω_encS hk, Nat.mod_eq_of_lt (y n).isLt]

#print axioms Describability.Alphabet.decS_encS

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem encS_injective (hk : 0 < k) : Function.Injective (encS (k := k)) := fun y z h => by
  rw [← decS_encS hk y, h, decS_encS hk z]

#print axioms Describability.Alphabet.encS_injective

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem encS_decS (hk : 0 < k) {ω : Cantor} (h : ∀ j, bokω (k := k) ω j = true) :
    encS (decS hk ω) = ω := by
  funext i
  have hb := h (i / k)
  simp only [bokω, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hb
  obtain ⟨hlt, hall⟩ := hb
  have hi := hall (i % k) (Nat.mod_lt _ hk)
  rw [Nat.div_add_mod'] at hi
  rw [hi]
  simp [encS, decS, toFin, Nat.mod_eq_of_lt hlt, eq_comm]

#print axioms Describability.Alphabet.encS_decS

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem mem_range_encS_iff (hk : 0 < k) (ω : Cantor) :
    (∃ y, encS (k := k) y = ω) ↔ ∀ j, bokω (k := k) ω j = true := by
  constructor
  · rintro ⟨y, rfl⟩ j
    exact bokω_encS hk y j
  · intro h
    exact ⟨decS hk ω, encS_decS hk h⟩

#print axioms Describability.Alphabet.mem_range_encS_iff

/-! ## Computability -/

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem primrec_bv : Primrec₂ (bv (k := k)) := by
  have hg : Primrec₂ fun (p : List Bool × ℕ) (r : ℕ) => p.1.getD (p.2 * k + r) false :=
    (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.const k)) Primrec.snd)
  have hm : Primrec fun p : List Bool × ℕ => (List.range k).map fun r => p.1.getD (p.2 * k + r) false :=
    Primrec.list_map (Primrec.const _) hg
  exact Primrec.list_findIdx hm Primrec.snd.to₂

#print axioms Describability.Alphabet.primrec_bv

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem primrec_bok : Primrec₂ (bok (k := k)) := by
  have hbv : Primrec fun p : List Bool × ℕ => bv (k := k) p.1 p.2 := primrec_bv
  have hin : Primrec₂ fun (p : List Bool × ℕ) (r : ℕ) =>
      (p.1.getD (p.2 * k + r) false == decide (r = bv (k := k) p.1 p.2)) :=
    Primrec.beq.comp ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.const k)) Primrec.snd))
      (Primrec.eq.decide.comp Primrec.snd (hbv.comp Primrec.fst))
  exact Primrec.and.comp (Primrec.nat_lt.decide.comp hbv (Primrec.const k))
    (Primrec.list_all (Primrec.const _) hin)

#print axioms Describability.Alphabet.primrec_bok

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem primrec_valid : Primrec (valid (k := k)) :=
  Primrec.list_all (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length
    (Primrec.const k))) primrec_bok

#print axioms Describability.Alphabet.primrec_valid

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem primrec_toFin (hk : 0 < k) : Primrec (toFin hk) :=
  Primrec.fin_val_iff.1 (Primrec.nat_mod.comp Primrec.id (Primrec.const k))

#print axioms Describability.Alphabet.primrec_toFin

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem primrec_decL (hk : 0 < k) : Primrec (decL hk) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length
    (Primrec.const k))) ((primrec_toFin hk).comp primrec_bv)

#print axioms Describability.Alphabet.primrec_decL

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem decS_eq_pref (hk : 0 < k) (ω : Cantor) (n : ℕ) :
    decS hk ω n = toFin hk (bv (k := k) (pref ω ((n + 1) * k)) n) := by
  rw [bv_pref ω le_rfl]
  rfl

#print axioms Describability.Alphabet.decS_eq_pref

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem computable_decS (hk : 0 < k) {ω : Cantor} (hω : Computable ω) :
    Computable (decS hk ω) := by
  have hp : Computable fun n : ℕ => pref ω ((n + 1) * k) :=
    (computable_prefN hω).comp (Primrec.nat_mul.comp Primrec.succ (Primrec.const k)).to_comp
  have hf : Computable fun p : List Bool × ℕ => toFin hk (bv (k := k) p.1 p.2) :=
    ((primrec_toFin hk).comp primrec_bv).to_comp
  have hpair : Computable fun n : ℕ => (pref ω ((n + 1) * k), n) := Computable.pair hp Computable.id
  have h : Computable fun n : ℕ => toFin hk (bv (k := k) (pref ω ((n + 1) * k)) n) :=
    (hf.comp hpair :)
  have he : decS hk ω = fun n => toFin hk (bv (k := k) (pref ω ((n + 1) * k)) n) :=
    funext (decS_eq_pref hk ω)
  rw [he]
  exact h

#print axioms Describability.Alphabet.computable_decS

/-! ## Lemma 8 for a finite alphabet -/

/-- In the paper: the remark after Corollary 10, Lemma 8 for an arbitrary finite alphabet: if
C ⊆ (Fin k)^ℕ is a Π⁰₁ class (C = {y | ∀ n, B(y↾n)}, B computable) and x is an isolated point of C
(C ∩ [x↾n₀] = {x}), then x is computable. -/
theorem lemma8_fin (B : List (Fin k) → Bool) (hB : Computable B) (x : ℕ → Fin k)
    (hx : ∀ n, B (prefN x n) = true) (n₀ : ℕ)
    (hiso : {y | ∀ n, B (prefN y n) = true} ∩ {y | prefN y n₀ = prefN x n₀} = {x}) :
    Computable x := by
  have hk : 0 < k := Fin.pos (x 0)
  -- the encoded class
  let B' : List Bool → Bool := fun σ => valid (k := k) σ && B (decL hk σ)
  have hB' : Computable B' :=
    (Primrec.and.to_comp.comp (primrec_valid (k := k)).to_comp
      (hB.comp (primrec_decL hk).to_comp) :)
  have hmem : ∀ ω, ω ∈ C B' ↔ ∃ y, (∀ n, B (prefN y n) = true) ∧ encS y = ω := by
    intro ω
    simp only [C, mem_ofPred_eq, B', Bool.and_eq_true, valid_pref_iff hk, decL_pref]
    constructor
    · intro h
      have hall : ∀ j, bokω (k := k) ω j = true := fun j =>
        (h ((j + 1) * k)).1 j (by rw [Nat.mul_div_cancel _ hk]; omega)
      refine ⟨decS hk ω, fun n => ?_, encS_decS hk hall⟩
      have := (h (n * k)).2
      rwa [Nat.mul_div_cancel _ hk] at this
    · rintro ⟨y, hy, rfl⟩ t
      refine ⟨fun j _ => bokω_encS hk y j, ?_⟩
      rw [decS_encS]
      exact hy _
  have hxC : encS x ∈ C B' := (hmem _).2 ⟨x, hx, rfl⟩
  have hiso' : C B' ∩ PiNat.cylinder (encS x) (n₀ * k) = {encS x} := by
    ext ω
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hω, hcyl⟩
      obtain ⟨y, hy, rfl⟩ := (hmem ω).1 hω
      have hp := (pref_eq_iff_mem_cylinder (encS x) (encS y) (n₀ * k)).2 hcyl
      have hd := congrArg (decL hk) hp
      rw [decL_pref, decL_pref, decS_encS, decS_encS, Nat.mul_div_cancel _ hk] at hd
      have : y ∈ {y | ∀ n, B (prefN y n) = true} ∩ {y | prefN y n₀ = prefN x n₀} := ⟨hy, hd⟩
      rw [hiso] at this
      rw [this]
    · rintro rfl
      exact ⟨hxC, PiNat.self_mem_cylinder _ _⟩
  have hc := lemma8 B' hB' (encS x) hxC (n₀ * k) hiso'
  rw [← decS_encS hk x]
  exact computable_decS hk hc

#print axioms Describability.Alphabet.lemma8_fin

/-! ## Theorem 9 for a finite alphabet -/

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem mk_image_encS (hk : 0 < k) (H : Set (ℕ → Fin k)) :
    Cardinal.mk (encS '' H) = Cardinal.mk H :=
  Cardinal.mk_image_eq (encS_injective hk)

#print axioms Describability.Alphabet.mk_image_encS

-- Auxiliary lemma for the finite-alphabet case; no separate counterpart in the paper.
theorem excludes_image (hk : 0 < k) {H : Set (ℕ → Fin k)} (hK : ExcludesMachinesN H) :
    ExcludesMachines (encS '' H) := by
  rintro ω ⟨y, hy, rfl⟩ hc
  exact hK y hy (by rw [← decS_encS hk y]; exact computable_decS hk hc)

#print axioms Describability.Alphabet.excludes_image

/-- In the paper: the remark after Corollary 10, the first claim of Theorem 9 for an arbitrary
finite alphabet: a nonempty H ⊆ (Fin k)^ℕ that excludes all machines and is effectively verifiable
in the limit has the cardinality of the continuum. -/
theorem thm9_limit_fin {H : Set (ℕ → Fin k)} (hH : EffLimitVerifiableN H) (hne : H.Nonempty)
    (hK : ExcludesMachinesN H) : Cardinal.mk H = Cardinal.continuum := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hk : 0 < k := Fin.pos (y₀ 0)
  obtain ⟨M, hM, hMH⟩ := hH
  have hlim : EffLimitVerifiable (encS '' H) := by
    refine ⟨fun σ => valid (k := k) σ && M (decL hk σ),
      (Primrec.and.to_comp.comp (primrec_valid (k := k)).to_comp
        (hM.comp (primrec_decL hk).to_comp) :), fun ω => ?_⟩
    simp only [Bool.and_eq_true, valid_pref_iff hk, decL_pref]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs⟩ := (hMH y).1 hy
      refine ⟨s * k, fun t ht => ⟨fun j _ => bokω_encS hk y j, ?_⟩⟩
      rw [decS_encS]
      exact hs _ ((Nat.le_div_iff_mul_le hk).2 ht)
    · rintro ⟨s, hs⟩
      have hall : ∀ j, bokω (k := k) ω j = true := fun j =>
        (hs (max s ((j + 1) * k)) (le_max_left _ _)).1 j
          ((Nat.le_div_iff_mul_le hk).2 (le_max_right _ _))
      refine ⟨decS hk ω, (hMH _).2 ⟨s, fun n hn => ?_⟩, encS_decS hk hall⟩
      have := (hs (n * k) (le_trans hn (Nat.le_mul_of_pos_right n hk))).2
      rwa [Nat.mul_div_cancel _ hk] at this
  rw [← mk_image_encS hk]
  exact thm9_limit hlim ⟨_, y₀, hy₀, rfl⟩ (excludes_image hk hK)

#print axioms Describability.Alphabet.thm9_limit_fin

/-- In the paper: the remark after Corollary 10, the second claim of Theorem 9 for an arbitrary
finite alphabet: a nonempty H ⊆ (Fin k)^ℕ that excludes all machines and is effectively surely
refutable has the cardinality of the continuum. -/
theorem thm9_refutable_fin {H : Set (ℕ → Fin k)} (hH : EffSurelyRefutableN H) (hne : H.Nonempty)
    (hK : ExcludesMachinesN H) : Cardinal.mk H = Cardinal.continuum := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hk : 0 < k := Fin.pos (y₀ 0)
  obtain ⟨M, hM, hMH⟩ := hH
  have href : EffSurelyRefutable (encS '' H) := by
    refine ⟨fun σ => !valid (k := k) σ || M (decL hk σ),
      (Primrec.or.to_comp.comp (Primrec.not.comp (primrec_valid (k := k))).to_comp
        (hM.comp (primrec_decL hk).to_comp) :), fun ω => ?_⟩
    simp only [mem_compl_iff, Bool.or_eq_true, Bool.not_eq_true', decL_pref]
    constructor
    · intro hω
      by_cases hall : ∀ j, bokω (k := k) ω j = true
      · have hy : decS hk ω ∉ H := fun hy => hω ⟨_, hy, encS_decS hk hall⟩
        obtain ⟨n, hn⟩ := (hMH _).1 hy
        refine ⟨n * k, Or.inr ?_⟩
        rwa [Nat.mul_div_cancel _ hk]
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        refine ⟨(j + 1) * k, Or.inl ?_⟩
        have : ¬ valid (k := k) (pref ω ((j + 1) * k)) = true := by
          rw [valid_pref_iff hk]
          intro h
          exact hj (h j (by rw [Nat.mul_div_cancel _ hk]; omega))
        simpa using this
    · rintro ⟨t, ht⟩ ⟨y, hy, rfl⟩
      rcases ht with ht | ht
      · have : valid (k := k) (pref (encS y) t) = true :=
          (valid_pref_iff hk _ t).2 fun j _ => bokω_encS hk y j
        simp [this] at ht
      · rw [decS_encS] at ht
        exact (hMH y).2 ⟨_, ht⟩ hy
  rw [← mk_image_encS hk]
  exact thm9_refutable href ⟨_, y₀, hy₀, rfl⟩ (excludes_image hk hK)

#print axioms Describability.Alphabet.thm9_refutable_fin

end Alphabet

end Describability
