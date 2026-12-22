import Describability.Remarks

/-!
# Row H4 of Proposition 12, Proposition 13 and Theorem 14(a) in the paper's own representation

`Prop13.lean` takes a behaviour in the form `y : ℕ → Bool × ℕ`, where the n-th question is the
formula with code n (for a non-sentence code the answer is fixed to (false, 0)). Section 4.4 of
the paper instead takes an enumeration σ₀, σ₁, … of the sentences, and codes the answer pair
(tₙ, wₙ) **into a single natural number**: y ∈ ℕ^ℕ.

Here we formalize this representation as well, for an arbitrary computable, repetition-free
enumeration σ of all sentences (`SentEnum`) and a bijective coding of pairs ((t, w) ↦ 2w + t,
`encP`, `decP`), and we prove that every part of Proposition 13 and Theorem 14(a)
also holds for this representation:

* `H5P_eq_singleton`: H5 = {y*};
* `prop13_refutableP`: H5 is effectively surely refutable;
* `prop13_excludesP`: H5 excludes all machines;
* `prop13_formatP`, `thm14aP`: the certification formats.

Likewise for row H4 of Proposition 12 (there the answer is a single bit, ω(n) is the answer given
to the sentence σₙ):

* `prop12_H4P`: H4 excludes all machines, is effectively surely refutable, refutable in the limit
  and verifiable in the limit;
* `H4P_card`: H4 has the cardinality of the continuum.

Finally `sentEnumStd` shows that such an enumeration exists (the sentence codes in increasing
order), so the hypotheses are not vacuous.

The proof is a computable reindexing (G: ℕ^ℕ → (Bool × ℕ)^ℕ) that transfers initial segments
computably (`Γ`, `ℓ`). Thus the earlier remark "this is just a renaming" is now a proof.
-/

namespace Describability

open Formula

/-! ## First hit in a finite search -/

/-- The first `some` value in the sequence g 0, …, g (N−1). -/
def firstSome (g : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => (firstSome g k).elim (g k) some

-- Auxiliary lemma for the reindexing of Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem firstSome_eq_none (g : ℕ → Option ℕ) (N : ℕ) :
    firstSome g N = none ↔ ∀ K < N, g K = none := by
  induction N with
  | zero => simp [firstSome]
  | succ N ih =>
    simp only [firstSome]
    cases h : firstSome g N with
    | none =>
      simp only [Option.elim]
      rw [ih] at h
      constructor
      · intro hg K hK
        rcases Nat.lt_succ_iff_lt_or_eq.1 hK with hK | rfl
        · exact h K hK
        · exact hg
      · intro hK; exact hK N (Nat.lt_succ_self N)
    | some v =>
      simp only [Option.elim, reduceCtorEq, false_iff]
      intro hK
      have : firstSome g N = none := (ih).2 fun K hK' => hK K (Nat.lt_succ_of_lt hK')
      rw [h] at this; cases this

#print axioms Describability.firstSome_eq_none

-- Auxiliary lemma for the reindexing of Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem firstSome_of_first (g : ℕ → Option ℕ) {K v : ℕ} (hK : g K = some v)
    (hlt : ∀ K' < K, g K' = none) : ∀ N, K < N → firstSome g N = some v := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [firstSome]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h | rfl
    · rw [ih h]; rfl
    · rw [(firstSome_eq_none g K).2 hlt]; exact hK

#print axioms Describability.firstSome_of_first

-- Auxiliary lemma for the reindexing of Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem firstSome_eq_rec (g : ℕ → Option ℕ) (N : ℕ) :
    firstSome g N = Nat.rec (motive := fun _ => Option ℕ) none
      (fun k acc => Option.casesOn (motive := fun _ => Option ℕ) acc (g k) some) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [firstSome]
    rw [ih]
    cases (Nat.rec (motive := fun _ => Option ℕ) none
      (fun k acc => Option.casesOn (motive := fun _ => Option ℕ) acc (g k) some) N) <;> rfl

#print axioms Describability.firstSome_eq_rec

/-! ## The enumeration of sentences -/

/-- A computable, repetition-free enumeration σ₀, σ₁, … of the sentences that lists every
sentence (the enumeration of Section 4.4 of the paper). -/
structure SentEnum where
  /-- σₙ. -/
  σ : ℕ → Formula
  /-- The enumeration is computable. -/
  computable : Computable σ
  /-- Every entry is a sentence. -/
  closed : ∀ n, (σ n).ClosedBelow 0
  /-- There is no repetition. -/
  inj : Function.Injective σ
  /-- Every sentence occurs. -/
  onto : ∀ φ : Formula, φ.ClosedBelow 0 → ∃ n, σ n = φ

/-- The code of the pair (t, w): 2w + t (a bijection between Bool × ℕ and ℕ; the paper's pair
"coded into a single number"). -/
def encP (p : Bool × ℕ) : ℕ := 2 * p.2 + p.1.toNat

/-- Decoding of the code. -/
def decP (k : ℕ) : Bool × ℕ := (decide (k % 2 = 1), k / 2)

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem decP_encP (p : Bool × ℕ) : decP (encP p) = p := by
  obtain ⟨b, w⟩ := p
  cases b <;> simp [decP, encP]; omega

#print axioms Describability.decP_encP

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem encP_decP (k : ℕ) : encP (decP k) = k := by
  simp only [encP, decP]
  by_cases h : k % 2 = 1 <;> simp [h] <;> omega

#print axioms Describability.encP_decP

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem primrec_decP : Primrec decP :=
  Primrec.pair (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 1)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))

#print axioms Describability.primrec_decP

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem primrec_encP : Primrec encP :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    ((Primrec.dom_bool Bool.toNat).comp Primrec.fst)

#print axioms Describability.primrec_encP

namespace SentEnum

variable (S : SentEnum)

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem exists_inv (m : ℕ) : ∃ n, (fm m).ClosedBelow 0 → S.σ n = fm m := by
  by_cases h : (fm m).ClosedBelow 0
  · obtain ⟨n, hn⟩ := S.onto _ h; exact ⟨n, fun _ => hn⟩
  · exact ⟨0, fun h' => absurd h' h⟩

#print axioms Describability.SentEnum.exists_inv

/-- The index of the sentence with code m in the enumeration (0 for a non-sentence code). -/
noncomputable def inv (m : ℕ) : ℕ := Nat.find (S.exists_inv m)

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem σ_inv {m : ℕ} (h : (fm m).ClosedBelow 0) : S.σ (S.inv m) = fm m :=
  Nat.find_spec (S.exists_inv m) h

#print axioms Describability.SentEnum.σ_inv

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem inv_enc_σ (n : ℕ) : S.inv (enc (S.σ n)) = n := by
  apply S.inj
  rw [S.σ_inv (by simpa [dec_enc] using S.closed n)]
  exact dec_enc _

#print axioms Describability.SentEnum.inv_enc_σ

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem computable_inv : Computable S.inv := by
  have hcb : Primrec fun m : ℕ => Formula.cb 0 (fm m) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0))
  have hp : Computable₂ fun (m n : ℕ) => (!Formula.cb 0 (fm m) || decide (enc (S.σ n) = m)) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp.comp
      (Primrec.not.comp (hcb.comp Primrec.fst)).to_comp
      (Primrec.eq.decide.to_comp.comp ((primrec_enc.to_comp.comp S.computable).comp Computable.snd)
        Computable.fst)
  have hf := Partrec.rfind (p := fun (m n : ℕ) =>
    Part.some (!Formula.cb 0 (fm m) || decide (enc (S.σ n) = m))) hp.partrec.to₂
  refine hf.of_eq fun m => ?_
  classical
  have key : ∀ n, (!Formula.cb 0 (fm m) || decide (enc (S.σ n) = m)) =
      decide ((fm m).ClosedBelow 0 → S.σ n = fm m) := fun n => by
    have h1 : (enc (S.σ n) = m) ↔ S.σ n = fm m :=
      ⟨fun h => by rw [← h]; exact (dec_enc _).symm, fun h => by rw [h, enc_dec]⟩
    by_cases hc : (fm m).ClosedBelow 0
    · simp [(Formula.cb_iff 0 _).2 hc, hc, h1]
    · have : Formula.cb 0 (fm m) = false := by
        cases h : Formula.cb 0 (fm m)
        · rfl
        · exact absurd ((Formula.cb_iff 0 _).1 h) hc
      simp [this, hc]
  apply Part.eq_some_iff.2
  refine Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_true_iff]
    exact Nat.find_spec (S.exists_inv m)
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min (S.exists_inv m) hk

#print axioms Describability.SentEnum.computable_inv

/-! ## H5 in the paper's representation -/

/-- The paper's H5: y ∈ ℕ^ℕ, y(n) is the code of the pair (tₙ, wₙ) given to the sentence σₙ. The
answer given to the sentence s is thus decP (y(i)), where i is the index of s (σᵢ = s). The
conditions are the H5 conditions of `Tarski.lean`. -/
def H5P : Set (ℕ → ℕ) := {y | H5 (fun s : Sentence => decP (y (S.inv (enc s.1))))}

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem σ_inv_sentence (s : Sentence) : S.σ (S.inv (enc s.1)) = s.1 := by
  rw [S.σ_inv (by simpa [dec_enc] using s.2)]
  exact dec_enc _

#print axioms Describability.SentEnum.σ_inv_sentence

/-- Reindexing: from the paper's representation to the representation of `Prop13.lean`. -/
noncomputable def G (y : ℕ → ℕ) (m : ℕ) : Bool × ℕ :=
  bif Formula.cb 0 (fm m) then decP (y (S.inv m)) else (false, 0)

/-- Reverse reindexing: from the representation of `Prop13.lean` to the paper's. -/
def F (z : ℕ → Bool × ℕ) (n : ℕ) : ℕ := encP (z (enc (S.σ n)))

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem G_enc (y : ℕ → ℕ) (s : Sentence) : S.G y (enc s.1) = decP (y (S.inv (enc s.1))) := by
  have : Formula.cb 0 (fm (enc s.1)) = true := by
    rw [Formula.cb_iff]; simpa [dec_enc] using s.2
  simp [G, this]

#print axioms Describability.SentEnum.G_enc

/-- y is in the paper's H5 iff its reindexing is in the H5 of `Prop13.lean`. -/
theorem mem_H5P_iff (y : ℕ → ℕ) : y ∈ S.H5P ↔ S.G y ∈ H5N := by
  have hfun : (fun s : Sentence => S.G y (enc s.1)) = fun s : Sentence => decP (y (S.inv (enc s.1))) :=
    funext (S.G_enc y)
  simp only [H5P, H5N, Set.mem_ofPred_eq, hfun]
  constructor
  · intro h
    refine ⟨fun n hn => ?_, h⟩
    have : Formula.cb 0 (fm n) = false := by
      cases hc : Formula.cb 0 (fm n)
      · rfl
      · exact absurd ((Formula.cb_iff 0 _).1 hc) hn
    simp [G, this]
  · exact fun h => h.2

#print axioms Describability.SentEnum.mem_H5P_iff

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem F_G (y : ℕ → ℕ) : S.F (S.G y) = y := by
  funext n
  have h := S.G_enc y ⟨S.σ n, S.closed n⟩
  simp only at h
  simp only [F, h, S.inv_enc_σ, encP_decP]

#print axioms Describability.SentEnum.F_G

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem primrec_cb0 : Primrec fun m : ℕ => Formula.cb 0 (fm m) :=
  primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0))

#print axioms Describability.SentEnum.primrec_cb0

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem computable_G {y : ℕ → ℕ} (hy : Computable y) : Computable (S.G y) :=
  Computable.cond primrec_cb0.to_comp
    (primrec_decP.to_comp.comp (hy.comp S.computable_inv))
    (Computable.const _)

#print axioms Describability.SentEnum.computable_G

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem computable_F {z : ℕ → Bool × ℕ} (hz : Computable z) : Computable (S.F z) :=
  primrec_encP.to_comp.comp (hz.comp ((primrec_enc.to_comp).comp S.computable))

#print axioms Describability.SentEnum.computable_F

/-- In the paper: Proposition 13, first sentence, in the paper's representation: H5 = {y*},
where y* is the sequence of codes of the truth values and least witnesses. -/
theorem H5P_eq_singleton : S.H5P = {S.F yNStar} := by
  ext y
  rw [S.mem_H5P_iff, prop13_singleton, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · intro h; rw [← h, S.F_G]
  · rintro rfl
    funext m
    simp only [G, F]
    cases hc : Formula.cb 0 (fm m) with
    | false =>
      have hn : ¬ (fm m).ClosedBelow 0 := fun h => by rw [(Formula.cb_iff 0 _).2 h] at hc; cases hc
      simp [yNStar, hn]
    | true =>
      simp only [Bool.cond_true, S.σ_inv ((Formula.cb_iff 0 _).1 hc), enc_dec, decP_encP]

#print axioms Describability.SentEnum.H5P_eq_singleton

/-- In the paper: Proposition 13, "H5 excludes all machines", in the paper's representation. -/
theorem prop13_excludesP : ExcludesMachinesN S.H5P := fun y hy hc =>
  prop13_excludes _ ((S.mem_H5P_iff y).1 hy) (S.computable_G hc)

#print axioms Describability.SentEnum.prop13_excludesP

/-! ## Transfer of initial segments -/

/-- ℓ(L): the initial segment of this length of the reindexed behaviour can be read off from
y↾L: the first sentence code m whose index is ≥ L. -/
noncomputable def ell (L : ℕ) : ℕ :=
  (List.range (enc (S.σ L) + 1)).findIdx fun m => Formula.cb 0 (fm m) && decide (L ≤ S.inv m)

/-- Γ(l): the first ℓ(L) answers of the reindexed behaviour, from y↾L. -/
noncomputable def Γ (l : List ℕ) : List (Bool × ℕ) :=
  (List.range (S.ell l.length)).map fun m =>
    bif Formula.cb 0 (fm m) then decP (l.getD (S.inv m) 0) else (false, 0)

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem inv_lt_of_lt_ell {L m : ℕ} (hm : m < S.ell L) (hc : (fm m).ClosedBelow 0) : S.inv m < L := by
  have hlen : S.ell L ≤ enc (S.σ L) + 1 := by
    have := List.findIdx_le_length (p := fun m => Formula.cb 0 (fm m) && decide (L ≤ S.inv m))
      (xs := List.range (enc (S.σ L) + 1))
    simpa [ell] using this
  have := List.not_of_lt_findIdx (p := fun m => Formula.cb 0 (fm m) && decide (L ≤ S.inv m))
    (xs := List.range (enc (S.σ L) + 1)) (i := m) hm
  simp only [List.getElem_range, (Formula.cb_iff 0 _).2 hc, Bool.true_and,
    decide_eq_false_iff_not, not_le] at this
  exact this

#print axioms Describability.SentEnum.inv_lt_of_lt_ell

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem prefN_eq_map {α : Type*} (y : ℕ → α) (L : ℕ) : prefN y L = (List.range L).map y := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [prefN]

#print axioms Describability.SentEnum.prefN_eq_map

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem Γ_prefN (y : ℕ → ℕ) (L : ℕ) : S.Γ (prefN y L) = prefN (S.G y) (S.ell L) := by
  rw [Γ, length_prefN, prefN_eq_map (S.G y)]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  simp only [G]
  cases hc : Formula.cb 0 (fm m) with
  | false => rfl
  | true =>
    simp only [Bool.cond_true]
    rw [getD_prefN y 0 (S.inv_lt_of_lt_ell hm ((Formula.cb_iff 0 _).1 hc))]

#print axioms Describability.SentEnum.Γ_prefN

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem exists_bound (N : ℕ) : ∃ L, ∀ m < N, (fm m).ClosedBelow 0 → S.inv m < L := by
  induction N with
  | zero => exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ N ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨max L (S.inv N + 1), fun m hm hc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact lt_of_lt_of_le (hL m h hc) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

#print axioms Describability.SentEnum.exists_bound

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem ell_unbounded (N : ℕ) : ∃ L, N ≤ S.ell L := by
  obtain ⟨L, hL⟩ := S.exists_bound N
  refine ⟨L, ?_⟩
  by_contra hlt
  push Not at hlt
  set p := fun m => Formula.cb 0 (fm m) && decide (L ≤ S.inv m)
  set xs := List.range (enc (S.σ L) + 1)
  have hfl : xs.findIdx p < xs.length := by
    by_contra hge
    push Not at hge
    -- no hit: but m = enc (σ L) would be a hit
    have hall := List.findIdx_eq_length.1 (le_antisymm (List.findIdx_le_length) hge)
    have := hall (enc (S.σ L)) (List.mem_range.2 (Nat.lt_succ_self _))
    have hc : (fm (enc (S.σ L))).ClosedBelow 0 := by simpa [dec_enc] using S.closed L
    simp only [p, (Formula.cb_iff 0 _).2 hc, Bool.true_and, decide_eq_false_iff_not, not_le,
      S.inv_enc_σ] at this
    omega
  have hget := List.findIdx_getElem (w := hfl)
  simp only [xs, List.getElem_range, p, Bool.and_eq_true, decide_eq_true_eq] at hget
  have := hL _ hlt ((Formula.cb_iff 0 _).1 hget.1)
  have h2 := hget.2
  simp only [ell] at this h2
  omega

#print axioms Describability.SentEnum.ell_unbounded

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem computable_ell : Computable S.ell := by
  have hp : Computable₂ fun (L m : ℕ) => Formula.cb 0 (fm m) && decide (L ≤ S.inv m) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
      (primrec_cb0.comp Primrec.snd).to_comp
      (Primrec.nat_le.decide.to_comp.comp Computable.fst (S.computable_inv.comp Computable.snd))
  -- findIdx on the range = the first true index (with an upper bound), via nat_rec
  have hE : Computable fun L => enc (S.σ L) + 1 :=
    Primrec.succ.to_comp.comp (primrec_enc.to_comp.comp S.computable)
  have key : ∀ (q : ℕ → Bool) (N : ℕ), (List.range N).findIdx q =
      Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => bif decide (acc < k) then acc else
        bif q k then k else k + 1) N := by
    intro q N
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [List.range_succ, List.findIdx_append, List.length_range]
      rw [← ih]
      by_cases h : (List.range N).findIdx q < N
      · simp [h]
      · have hN : (List.range N).findIdx q = N :=
          le_antisymm (by simpa using List.findIdx_le_length (p := q) (xs := List.range N)) (by omega)
        cases hq : q N <;> simp [hN, hq, List.findIdx_cons, Nat.add_comm]
  have hh : Computable₂ fun (L : ℕ) (r : ℕ × ℕ) => bif decide (r.2 < r.1) then r.2 else
      bif (Formula.cb 0 (fm r.1) && decide (L ≤ S.inv r.1)) then r.1 else r.1 + 1 :=
    Computable.cond (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (Computable.cond (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.fst.comp Computable.snd)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hE (Computable.const 0) hh).of_eq fun L => ?_
  rw [ell, key]

#print axioms Describability.SentEnum.computable_ell

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem computable_Γ : Computable S.Γ := by
  have hget : Computable₂ fun (l : List ℕ) (m : ℕ) => l.getD (S.inv m) 0 :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst (S.computable_inv.comp Computable.snd)
  have hg : Computable₂ fun (l : List ℕ) (m : ℕ) =>
      bif Formula.cb 0 (fm m) then decP (l.getD (S.inv m) 0) else (false, 0) :=
    Computable.cond (primrec_cb0.to_comp.comp Computable.snd)
      (primrec_decP.to_comp.comp hget) (Computable.const _)
  have hN : Computable fun l : List ℕ => S.ell l.length := S.computable_ell.comp Computable.list_length
  -- (List.range N).map g = prefN g N, and prefN is computable (nat_rec)
  have h1 : Computable fun q : List ℕ × (ℕ × List (Bool × ℕ)) => q.2.2 :=
    Computable.snd.comp Computable.snd
  have h2 : Computable fun q : List ℕ × (ℕ × List (Bool × ℕ)) =>
      bif Formula.cb 0 (fm q.2.1) then decP (q.1.getD (S.inv q.2.1) 0) else (false, 0) :=
    hg.comp Computable.fst (Computable.fst.comp Computable.snd)
  have h : Computable₂ fun (l : List ℕ) (p : ℕ × List (Bool × ℕ)) =>
      p.2 ++ [bif Formula.cb 0 (fm p.1) then decP (l.getD (S.inv p.1) 0) else (false, 0)] :=
    Computable.list_concat.comp h1 h2
  refine (Computable.nat_rec hN (Computable.const []) h).of_eq fun l => ?_
  rw [Γ, ← prefN_eq_map, prefN_eq_rec]

#print axioms Describability.SentEnum.computable_Γ

/-! ## Proposition 13 and Theorem 14(a) in the paper's representation -/

/-- In the paper: Proposition 13, "H5 is effectively surely refutable", in the paper's
representation. -/
theorem prop13_refutableP : EffSurelyRefutableN S.H5P := by
  obtain ⟨M, hM, hiff⟩ := prop13_refutable
  refine ⟨fun l => decide (0 < (List.range ((S.Γ l).length + 1)).countP
    fun k => M ((S.Γ l).take k)), ?_, fun y => ?_⟩
  · have hp : Computable₂ fun (l : List ℕ) (k : ℕ) => M ((S.Γ l).take k) :=
      hM.comp ((Primrec.list_take.to_comp).comp Computable.snd (S.computable_Γ.comp Computable.fst))
    have hf : Computable fun l : List ℕ => List.range ((S.Γ l).length + 1) :=
      Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
        (Computable.list_length.comp S.computable_Γ))
    exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (CantorSpace.computable_list_countP hf hp)
  · rw [S.mem_H5P_iff, hiff]
    simp only [S.Γ_prefN, length_prefN, decide_eq_true_eq, List.countP_pos_iff, List.mem_range]
    constructor
    · rintro ⟨K, hK⟩
      obtain ⟨L, hL⟩ := S.ell_unbounded K
      exact ⟨L, K, by omega, by rw [take_prefN _ hL]; exact hK⟩
    · rintro ⟨L, K, hK, h⟩
      rw [take_prefN _ (by omega)] at h
      exact ⟨K, h⟩

#print axioms Describability.SentEnum.prop13_refutableP

/-- Transfer of the functional Φ: Φ'(l, n) = the first defined Φ(Γ(l)↾K, n), K ≤ |Γ(l)|. -/
noncomputable def transΦ (Φ : List (Bool × ℕ) → ℕ → Option ℕ) (l : List ℕ) (n : ℕ) : Option ℕ :=
  firstSome (fun K => Φ ((S.Γ l).take K) n) ((S.Γ l).length + 1)

-- Auxiliary lemma for the reindexing of Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem computable_transΦ {Φ : List (Bool × ℕ) → ℕ → Option ℕ} (hΦ : Computable₂ Φ) :
    Computable₂ (S.transΦ Φ) := by
  have hg : Computable₂ fun (a : List ℕ × ℕ) (K : ℕ) => Φ ((S.Γ a.1).take K) a.2 :=
    hΦ.comp ((Primrec.list_take.to_comp).comp Computable.snd
      (S.computable_Γ.comp (Computable.fst.comp Computable.fst))) (Computable.snd.comp Computable.fst)
  have hN : Computable fun a : List ℕ × ℕ => (S.Γ a.1).length + 1 :=
    Primrec.succ.to_comp.comp (Computable.list_length.comp (S.computable_Γ.comp Computable.fst))
  have hh : Computable₂ fun (a : List ℕ × ℕ) (q : ℕ × Option ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) q.2 (Φ ((S.Γ a.1).take q.1) a.2) some :=
    Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.option_some.comp Computable.snd).to₂
  refine (Computable.nat_rec hN (Computable.const none) hh).of_eq fun a => ?_
  simp only [transΦ]
  rw [firstSome_eq_rec]

#print axioms Describability.SentEnum.computable_transΦ

-- Auxiliary lemma for the reindexing of Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem outputs_trans {Φ : List (Bool × ℕ) → ℕ → Option ℕ} {y : ℕ → ℕ} {n v : ℕ}
    (h : Outputs Φ (S.G y) n v) : Outputs (S.transΦ Φ) y n v := by
  classical
  obtain ⟨K, hK, hlt⟩ := h
  have hex := S.ell_unbounded K
  have hval : ∀ L, S.transΦ Φ (prefN y L) n =
      firstSome (fun K' => Φ (prefN (S.G y) K') n) (S.ell L + 1) := by
    intro L
    simp only [transΦ, S.Γ_prefN, length_prefN]
    -- in the range K' ≤ ℓ(L): take K' (prefN _ ℓ) = prefN _ K'
    have : ∀ N, N ≤ S.ell L + 1 → firstSome (fun K' => Φ ((prefN (S.G y) (S.ell L)).take K') n) N =
        firstSome (fun K' => Φ (prefN (S.G y) K') n) N := by
      intro N hN
      induction N with
      | zero => rfl
      | succ N ih =>
        simp only [firstSome]
        rw [ih (by omega), take_prefN _ (by omega)]
    exact this _ le_rfl
  refine ⟨Nat.find hex, ?_, fun L' hL' => ?_⟩
  · rw [hval]
    exact firstSome_of_first (fun K' => Φ (prefN (S.G y) K') n) hK hlt _
      (Nat.lt_succ_of_le (Nat.find_spec hex))
  · rw [hval, firstSome_eq_none]
    intro K' hK'
    have : S.ell L' < K := by
      have := Nat.find_min hex hL'
      omega
    exact hlt K' (by omega)

#print axioms Describability.SentEnum.outputs_trans

-- Auxiliary lemma for the reindexing of Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem certFormat_trans {f : ℕ → ℕ} {Φ : List (Bool × ℕ) → ℕ → Option ℕ}
    (h : CertFormat f Φ H5N) : CertFormat f (S.transΦ Φ) S.H5P := by
  obtain ⟨hΦ, -, hout⟩ := h
  refine ⟨S.computable_transΦ hΦ, ⟨S.F yNStar, by rw [S.H5P_eq_singleton]; rfl⟩, fun y hy n => ?_⟩
  exact S.outputs_trans (hout _ ((S.mem_H5P_iff y).1 hy) n)

#print axioms Describability.SentEnum.certFormat_trans

/-- In the paper: Proposition 13, last sentence, in the paper's representation: χ_TA has an
effectively surely refutable certification format. (Here χ_TA is the 0–1 valued function on
formula codes, as in `prop13_format`.) -/
theorem prop13_formatP : ∃ Φ : List ℕ → ℕ → Option ℕ,
    CertFormat (fun n => bif chiTA n then 1 else 0) Φ S.H5P ∧ EffSurelyRefutableN S.H5P :=
  ⟨S.transΦ ΦTA, S.certFormat_trans prop13_format.1, S.prop13_refutableP⟩

#print axioms Describability.SentEnum.prop13_formatP

/-- In the paper: Theorem 14(a), in the paper's representation (y ∈ ℕ^ℕ, the σ-enumeration of the
sentences, answer pairs coded into numbers): every arithmetical f has a certification format in
which H is effectively surely refutable. -/
theorem thm14aP {f : ℕ → ℕ} (hf : ArithmeticFn f) :
    ∃ Φ : List ℕ → ℕ → Option ℕ, CertFormat f Φ S.H5P ∧ EffSurelyRefutableN S.H5P := by
  obtain ⟨Φ, hΦ, -⟩ := thm14a hf
  exact ⟨S.transΦ Φ, S.certFormat_trans hΦ, S.prop13_refutableP⟩

#print axioms Describability.SentEnum.thm14aP

/-! ## Row H4 of Proposition 12 in the paper's representation -/

open CantorSpace in
/-- The paper's H4: ω ∈ {0,1}^ℕ, ω(n) is the answer given to the sentence σₙ. ω "asserts" the
sentence s if ω(i) = 1, where σᵢ = s. -/
def AssertedP (ω : Cantor) (φ : Formula) : Prop := φ.ClosedBelow 0 ∧ ω (S.inv (enc φ)) = true

open CantorSpace in
/-- The paper's H4 with the σ-enumeration: (i) for every sentence σ, σ or ¬σ is asserted; (iii)
from a finite set of asserted sentences PA derives no contradiction. ((ii) follows from the other
two, as in `Prop12H4.lean`.) -/
def H4P : Set Cantor := {ω |
  (∀ φ : Formula, φ.ClosedBelow 0 → S.AssertedP ω φ ∨ S.AssertedP ω (neg φ)) ∧
  (∀ F : List Formula, (∀ φ ∈ F, S.AssertedP ω φ) → ¬ Prov (F.map neg))}

open CantorSpace in
/-- Reindexing into the formula-code representation. -/
noncomputable def G4 (ω : Cantor) : Cantor := fun m => Formula.cb 0 (fm m) && ω (S.inv m)

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem cb0_iff (m : ℕ) : Formula.cb 0 (fm m) = true ↔ (fm m).ClosedBelow 0 := Formula.cb_iff 0 _

#print axioms Describability.SentEnum.cb0_iff

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem asserted_G4 (ω : CantorSpace.Cantor) (φ : Formula) :
    Asserted (S.G4 ω) φ ↔ S.AssertedP ω φ := by
  simp only [Asserted, AssertedP, G4, Bool.and_eq_true, Formula.cb_iff, fm, dec_enc]
  constructor
  · rintro ⟨h, -, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨h, h, h2⟩

#print axioms Describability.SentEnum.asserted_G4

/-- ω is in the paper's H4 iff its reindexing is in the H4 of `Prop12H4.lean`. -/
theorem mem_H4P_iff (ω : CantorSpace.Cantor) : ω ∈ S.H4P ↔ S.G4 ω ∈ H4 := by
  simp only [H4P, H4, Set.mem_ofPred_eq]
  have h2 : ∀ φ : Formula, φ.ClosedBelow 0 →
      (S.G4 ω (enc φ) = true ↔ S.AssertedP ω φ) := fun φ hφ => by
    rw [← S.asserted_G4]; exact ⟨fun h => ⟨hφ, h⟩, fun h => h.2⟩
  constructor
  · rintro ⟨hc, hF⟩
    refine ⟨fun n hn => ?_, fun φ hφ => ?_, fun F hF' => hF F fun φ h => (S.asserted_G4 ω φ).1 (hF' φ h)⟩
    · simp only [G4]
      cases hc' : Formula.cb 0 (fm n)
      · rfl
      · exact absurd ((cb0_iff n).1 hc') hn
    · rw [h2 φ hφ, h2 (neg φ) hφ]; exact hc φ hφ
  · rintro ⟨-, hc, hF⟩
    refine ⟨fun φ hφ => ?_, fun F hF' => hF F fun φ h => (S.asserted_G4 ω φ).2 (hF' φ h)⟩
    rw [← h2 φ hφ, ← h2 (neg φ) hφ]; exact hc φ hφ

#print axioms Describability.SentEnum.mem_H4P_iff

/-- Reverse reindexing. -/
def F4 (ω : CantorSpace.Cantor) : CantorSpace.Cantor := fun n => ω (enc (S.σ n))

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem G4_F4_mem {ω : CantorSpace.Cantor} (h : ω ∈ H4) : S.G4 (S.F4 ω) = ω := by
  funext m
  simp only [G4, F4]
  by_cases hm : (fm m).ClosedBelow 0
  · rw [(cb0_iff m).2 hm, S.σ_inv hm, enc_dec]; rfl
  · cases hc : Formula.cb 0 (fm m)
    · exact (h.1 m hm).symm
    · exact absurd ((cb0_iff m).1 hc) hm

#print axioms Describability.SentEnum.G4_F4_mem

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem computable_G4 {ω : CantorSpace.Cantor} (hω : Computable ω) : Computable (S.G4 ω) :=
  (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp primrec_cb0.to_comp
    (hω.comp S.computable_inv)

#print axioms Describability.SentEnum.computable_G4

/-- Γ₄(l): the first ℓ(L) answers of the reindexed behaviour, from ω↾L. -/
noncomputable def Γ4 (l : List Bool) : List Bool :=
  (List.range (S.ell l.length)).map fun m => Formula.cb 0 (fm m) && l.getD (S.inv m) false

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Γ4_pref (ω : CantorSpace.Cantor) (L : ℕ) :
    S.Γ4 (CantorSpace.pref ω L) = CantorSpace.pref (S.G4 ω) (S.ell L) := by
  have hp : ∀ (y : CantorSpace.Cantor) (n : ℕ), CantorSpace.pref y n = prefN y n := fun _ _ => rfl
  rw [Γ4, hp, hp, length_prefN, prefN_eq_map (S.G4 ω)]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  simp only [G4]
  cases hc : Formula.cb 0 (fm m) with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    rw [getD_prefN ω false (S.inv_lt_of_lt_ell hm ((cb0_iff m).1 hc))]

#print axioms Describability.SentEnum.Γ4_pref

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem computable_Γ4 : Computable S.Γ4 := by
  have hg : Computable₂ fun (l : List Bool) (m : ℕ) => Formula.cb 0 (fm m) && l.getD (S.inv m) false :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
      (primrec_cb0.to_comp.comp Computable.snd)
      ((Primrec.list_getD false).to_comp.comp Computable.fst (S.computable_inv.comp Computable.snd))
  have hN : Computable fun l : List Bool => S.ell l.length := S.computable_ell.comp Computable.list_length
  have h1 : Computable fun q : List Bool × (ℕ × List Bool) => q.2.2 :=
    Computable.snd.comp Computable.snd
  have h2 : Computable fun q : List Bool × (ℕ × List Bool) =>
      Formula.cb 0 (fm q.2.1) && q.1.getD (S.inv q.2.1) false :=
    hg.comp Computable.fst (Computable.fst.comp Computable.snd)
  have h : Computable₂ fun (l : List Bool) (p : ℕ × List Bool) =>
      p.2 ++ [Formula.cb 0 (fm p.1) && l.getD (S.inv p.1) false] :=
    Computable.list_concat.comp h1 h2
  refine (Computable.nat_rec hN (Computable.const []) h).of_eq fun l => ?_
  rw [Γ4, ← prefN_eq_map, prefN_eq_rec]

#print axioms Describability.SentEnum.computable_Γ4

/-- In the paper: Proposition 12, row H4, first column, in the paper's representation: H4
excludes all machines. -/
theorem H4P_excludes : CantorSpace.ExcludesMachines S.H4P := fun ω hω hc =>
  H4_excludes _ ((S.mem_H4P_iff ω).1 hω) (S.computable_G4 hc)

#print axioms Describability.SentEnum.H4P_excludes

/-- H4 is nonempty in the paper's representation too. -/
theorem H4P_nonempty : S.H4P.Nonempty := by
  obtain ⟨ω, hω⟩ := H4_nonempty
  exact ⟨S.F4 ω, by rw [S.mem_H4P_iff, S.G4_F4_mem hω]; exact hω⟩

#print axioms Describability.SentEnum.H4P_nonempty

/-- The transported refuting method: there is K ≤ |Γ₄(l)| such that M rejects the segment
Γ₄(l)↾K. -/
noncomputable def refP (M : List Bool → Bool) (l : List Bool) : Bool :=
  decide (0 < (List.range ((S.Γ4 l).length + 1)).countP fun k => M ((S.Γ4 l).take k))

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem computable_refP {M : List Bool → Bool} (hM : Computable M) : Computable (S.refP M) := by
  have hp : Computable₂ fun (l : List Bool) (k : ℕ) => M ((S.Γ4 l).take k) :=
    hM.comp ((Primrec.list_take.to_comp).comp Computable.snd (S.computable_Γ4.comp Computable.fst))
  have hf : Computable fun l : List Bool => List.range ((S.Γ4 l).length + 1) :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
      (Computable.list_length.comp S.computable_Γ4))
  exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
    (CantorSpace.computable_list_countP hf hp)

#print axioms Describability.SentEnum.computable_refP

-- Auxiliary lemma for the reindexing of row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem refP_pref (M : List Bool → Bool) (ω : CantorSpace.Cantor) (L : ℕ) :
    S.refP M (CantorSpace.pref ω L) = true ↔ ∃ K ≤ S.ell L, M (CantorSpace.pref (S.G4 ω) K) = true := by
  simp only [refP, S.Γ4_pref, CantorSpace.length_pref, decide_eq_true_eq, List.countP_pos_iff,
    List.mem_range]
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K, by omega, by rwa [CantorSpace.take_pref _ (by omega)] at h⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K, by omega, by rwa [CantorSpace.take_pref _ hK]⟩

#print axioms Describability.SentEnum.refP_pref

/-- In the paper: Proposition 12, row H4, second column, in the paper's representation: H4 is
effectively surely refutable. -/
theorem H4P_effSurelyRefutable : CantorSpace.EffSurelyRefutable S.H4P := by
  obtain ⟨M, hM, hiff⟩ := H4_effSurelyRefutable
  refine ⟨S.refP M, S.computable_refP hM, fun ω => ?_⟩
  have h1 : ω ∈ S.H4Pᶜ ↔ S.G4 ω ∈ H4ᶜ := by
    simp only [Set.mem_compl_iff, S.mem_H4P_iff]
  rw [h1, hiff]
  simp only [S.refP_pref]
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨L, hL⟩ := S.ell_unbounded K
    exact ⟨L, K, hL, hK⟩
  · rintro ⟨L, K, -, h⟩
    exact ⟨K, h⟩

#print axioms Describability.SentEnum.H4P_effSurelyRefutable

/-- From sure refutability to refutation and verification in the limit, for a computable (not
only primitive recursive) method; a generalization of `limit_of_surelyRefutable`. -/
theorem limit_of_surelyRefutable' {H : Set CantorSpace.Cantor} (hH : CantorSpace.EffSurelyRefutable H) :
    CantorSpace.EffLimitRefutable H ∧ CantorSpace.EffLimitVerifiable H := by
  obtain ⟨M, hM, hiff⟩ := hH
  let M' : List Bool → Bool := fun l =>
    decide (0 < (List.range (l.length + 1)).countP fun k => M (l.take k))
  have hM' : Computable M' := by
    have hp : Computable₂ fun (l : List Bool) (k : ℕ) => M (l.take k) :=
      hM.comp ((Primrec.list_take.to_comp).comp Computable.snd Computable.fst)
    have hf : Computable fun l : List Bool => List.range (l.length + 1) :=
      Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.list_length)
    exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (CantorSpace.computable_list_countP hf hp)
  have key : ∀ ω t, M' (CantorSpace.pref ω t) = true ↔ ∃ k ≤ t, M (CantorSpace.pref ω k) = true := by
    intro ω t
    simp only [M', decide_eq_true_eq, List.countP_pos_iff, List.mem_range, CantorSpace.length_pref]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨k, by omega, by rwa [CantorSpace.take_pref ω (by omega)] at h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨k, by omega, by rwa [CantorSpace.take_pref ω hk]⟩
  have hH' : ∀ ω, ω ∉ H ↔ ∃ n, M (CantorSpace.pref ω n) = true := fun ω => hiff ω
  refine ⟨⟨M', hM', fun ω => ?_⟩, ⟨fun l => !M' l, (Primrec.not.to_comp.comp hM'), fun ω => ?_⟩⟩
  · rw [Set.mem_compl_iff, hH']
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, fun t ht => (key ω t).2 ⟨n, ht, hn⟩⟩
    · rintro ⟨s, hs⟩; obtain ⟨k, -, hk⟩ := (key ω s).1 (hs s le_rfl); exact ⟨k, hk⟩
  · constructor
    · intro hω
      refine ⟨0, fun t _ => ?_⟩
      cases h : M' (CantorSpace.pref ω t) with
      | false => show (!M' (CantorSpace.pref ω t)) = true; rw [h]; rfl
      | true =>
        obtain ⟨k, -, hk⟩ := (key ω t).1 h
        exact absurd ((hH' ω).2 ⟨k, hk⟩) (not_not.2 hω)
    · rintro ⟨s, hs⟩
      by_contra hω
      obtain ⟨n, hn⟩ := (hH' ω).1 hω
      have : (!M' (CantorSpace.pref ω (max s n))) = true := hs (max s n) (le_max_left _ _)
      rw [(key ω _).2 ⟨n, le_max_right _ _, hn⟩] at this
      exact Bool.noConfusion this

#print axioms Describability.SentEnum.limit_of_surelyRefutable'

/-- In the paper: Proposition 12, row H4, in the paper's representation (ω(n) is the answer given
to the sentence σₙ): H4 excludes all machines, is effectively surely refutable, refutable in the
limit and verifiable in the limit. -/
theorem prop12_H4P :
    CantorSpace.ExcludesMachines S.H4P ∧ CantorSpace.EffSurelyRefutable S.H4P ∧
      CantorSpace.EffLimitRefutable S.H4P ∧ CantorSpace.EffLimitVerifiable S.H4P :=
  ⟨S.H4P_excludes, S.H4P_effSurelyRefutable,
    (limit_of_surelyRefutable' S.H4P_effSurelyRefutable).1,
    (limit_of_surelyRefutable' S.H4P_effSurelyRefutable).2⟩

#print axioms Describability.SentEnum.prop12_H4P

/-- In the paper: Proposition 12, the sentence after row H4, in the paper's representation: the
class of complete extensions of PA has the cardinality of the continuum. -/
theorem H4P_card : Cardinal.mk S.H4P = Cardinal.continuum :=
  CantorSpace.thm9_refutable S.H4P_effSurelyRefutable S.H4P_nonempty S.H4P_excludes

#print axioms Describability.SentEnum.H4P_card

end SentEnum

/-! ## Such an enumeration exists (the hypotheses are not vacuous) -/

/-- The set of sentence codes (a decidable predicate). -/
abbrev IsSentCode (m : ℕ) : Prop := (fm m).ClosedBelow 0

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem sent_infinite : (Set.ofPred IsSentCode).Infinite := by
  -- the codes of the sentences of the form 0 = n̄ are pairwise distinct
  have hinj : Function.Injective fun k : ℕ => enc (Formula.eq .zero (Term.numeral k)) := by
    intro a b h
    have := congrArg Formula.dec h
    simp only [dec_enc, Formula.eq.injEq, true_and] at this
    have := congrArg (Term.eval ρ₀) this
    simpa using this
  refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
  show (fm _).ClosedBelow 0
  rw [fm, dec_enc]
  exact ⟨trivial, Term.closedBelow_numeral _ _⟩

#print axioms Describability.sent_infinite

/-- The number of sentence codes below m. -/
def cntSent (m : ℕ) : ℕ := (List.range m).countP fun i => Formula.cb 0 (fm i)

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem cntSent_eq_count (m : ℕ) : cntSent m = Nat.count IsSentCode m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.count_succ, ← ih, cntSent, List.range_succ, List.countP_append, ← cntSent]
    by_cases h : IsSentCode m
    · simp [h, (Formula.cb_iff 0 _).2 h]
    · have : Formula.cb 0 (fm m) = false := by
        cases hc : Formula.cb 0 (fm m)
        · rfl
        · exact absurd ((Formula.cb_iff 0 _).1 hc) h
      simp [h, this]

#print axioms Describability.cntSent_eq_count

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem exists_nthSent (n : ℕ) : ∃ m, IsSentCode m ∧ cntSent m = n :=
  ⟨Nat.nth IsSentCode n, Nat.nth_mem_of_infinite sent_infinite n,
    by rw [cntSent_eq_count, Nat.count_nth_of_infinite sent_infinite]⟩

#print axioms Describability.exists_nthSent

/-- The n-th sentence code (in increasing order). -/
noncomputable def nthSent (n : ℕ) : ℕ := Nat.find (exists_nthSent n)

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem eq_of_cntSent {a b : ℕ} (ha : IsSentCode a) (hb : IsSentCode b)
    (h : cntSent a = cntSent b) : a = b := by
  rw [cntSent_eq_count, cntSent_eq_count] at h
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (Nat.count_strict_mono ha hab).ne
  · rfl
  · exact absurd h (Nat.count_strict_mono hb hab).ne'

#print axioms Describability.eq_of_cntSent

-- Auxiliary lemma for the reindexing of Proposition 13; no separate counterpart in the paper (formalization tool).
theorem computable_nthSent : Computable nthSent := by
  have hcnt : Computable cntSent :=
    CantorSpace.computable_list_countP Primrec.list_range.to_comp
      (SentEnum.primrec_cb0.to_comp.comp Computable.snd).to₂
  have hp : Computable₂ fun (n m : ℕ) => Formula.cb 0 (fm m) && decide (cntSent m = n) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
      (SentEnum.primrec_cb0.to_comp.comp Computable.snd)
      (Primrec.eq.decide.to_comp.comp (hcnt.comp Computable.snd) Computable.fst)
  have hf := Partrec.rfind (p := fun (n m : ℕ) =>
    Part.some (Formula.cb 0 (fm m) && decide (cntSent m = n))) hp.partrec.to₂
  refine hf.of_eq fun n => ?_
  classical
  have key : ∀ m, (Formula.cb 0 (fm m) && decide (cntSent m = n)) =
      decide (IsSentCode m ∧ cntSent m = n) := fun m => by
    by_cases h : IsSentCode m
    · simp [h, (Formula.cb_iff 0 _).2 h]
    · have : Formula.cb 0 (fm m) = false := by
        cases hc : Formula.cb 0 (fm m)
        · rfl
        · exact absurd ((Formula.cb_iff 0 _).1 hc) h
      simp [h, this]
  apply Part.eq_some_iff.2
  refine Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_true_iff]
    exact Nat.find_spec (exists_nthSent n)
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min (exists_nthSent n) hk

#print axioms Describability.computable_nthSent

/-- The enumeration of sentences in increasing order of codes satisfies the conditions of
`SentEnum`; hence the theorems stated for the paper's representation follow from a non-vacuous
hypothesis. -/
noncomputable def sentEnumStd : SentEnum where
  σ n := fm (nthSent n)
  computable := primrec_dec.to_comp.comp computable_nthSent
  closed n := (Nat.find_spec (exists_nthSent n)).1
  inj a b h := by
    have h' : nthSent a = nthSent b := by
      have := congrArg enc h
      simpa [fm, enc_dec] using this
    have ha := (Nat.find_spec (exists_nthSent a)).2
    have hb := (Nat.find_spec (exists_nthSent b)).2
    change cntSent (nthSent a) = a at ha
    change cntSent (nthSent b) = b at hb
    rw [← ha, ← hb, h']
  onto φ hφ := by
    refine ⟨cntSent (enc φ), ?_⟩
    have hs : IsSentCode (enc φ) := by simpa [IsSentCode, fm, dec_enc] using hφ
    have := Nat.find_spec (exists_nthSent (cntSent (enc φ)))
    have heq : nthSent (cntSent (enc φ)) = enc φ := eq_of_cntSent this.1 hs this.2
    show fm (nthSent _) = φ
    rw [heq, fm, dec_enc]

end Describability
