import Describability.Godel

/-!
# The full form of Proposition 13 and part (a) of Theorem 14

Here, similarly to Section 4.4 of the paper, a behaviour is a sequence `y : ℕ → Bool × ℕ`: the
n-th question is the formula `Formula.dec n` (the n-th formula in the Gödel numbering), and the
answer is a pair (tₙ, wₙ).

Deviation from the paper: the paper takes an enumeration σ₀, σ₁, … of the *sentences*. Here the
questions are the codes of all formulas; for those n that do not code a sentence, H5 prescribes
the fixed answer (false, 0) ("not a question"). The set of sentence codes is primitive recursively
decidable, so this differs from the paper's enumeration only by a computable reindexing. In the
paper the pair (tₙ, wₙ) is coded into a single natural number; here it is `Bool × ℕ`, which is
primitive recursively isomorphic to `ℕ` (`Primcodable`).
-/

namespace Describability

open Formula

/-! ## Behaviours and effective testing on ℕ^ℕ-type spaces -/

/-- The first `n` answers. -/
def prefN {α : Type*} (y : ℕ → α) (n : ℕ) : List α := List.ofFn fun i : Fin n => y i

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
@[simp] theorem length_prefN {α : Type*} (y : ℕ → α) (n : ℕ) : (prefN y n).length = n := by
  simp [prefN]

#print axioms Describability.length_prefN

/-- Effectively surely refutable hypothesis (Sections 2.4–2.5 of the paper, for an ℕ^ℕ-type
space): a computable method says "no" at some point exactly on the behaviours outside H. -/
def EffSurelyRefutableN {α : Type*} [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∃ M : List α → Bool, Computable M ∧ ∀ y, y ∉ H ↔ ∃ n, M (prefN y n) = true

/-- Excludes all machines: it has no computable element. -/
def ExcludesMachinesN {α : Type*} [Primcodable α] (H : Set (ℕ → α)) : Prop :=
  ∀ y ∈ H, ¬ Computable y

/-- Answer from a finite segment (`(false, 0)` outside the segment). -/
def ans (l : List (Bool × ℕ)) (i : ℕ) : Bool × ℕ := l.getD i (false, 0)

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem ans_pref (y : ℕ → Bool × ℕ) {i L : ℕ} (h : i < L) : ans (prefN y L) i = y i := by
  simp [ans, prefN, List.getD_eq_getElem?_getD, h]

#print axioms Describability.ans_pref

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem primrec_ans : Primrec₂ ans := Primrec.list_getD (false, 0)

#print axioms Describability.primrec_ans

/-! ## H5 in indexed form -/

/-- The questions: σₙ = the n-th formula. -/
abbrev fm (n : ℕ) : Formula := Formula.dec n

/-- H5 (Section 4.4 of the paper) in indexed form: for sentences the H5 conditions of
`Tarski.lean` (the answer to the n-th sentence is `y n`), for indices not coding a sentence the
answer is `(false, 0)`. -/
def H5N : Set (ℕ → Bool × ℕ) :=
  {y | (∀ n, ¬ (fm n).ClosedBelow 0 → y n = (false, 0)) ∧
    H5 (fun σ : Sentence => y (Formula.enc σ.1))}

/-- y* in indexed form. -/
noncomputable def yNStar (n : ℕ) : Bool × ℕ :=
  if h : (fm n).ClosedBelow 0 then yStar ⟨fm n, h⟩ else (false, 0)

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem yNStar_enc (φ : Formula) (h : φ.ClosedBelow 0) : yNStar (Formula.enc φ) = yStar ⟨φ, h⟩ := by
  have h' : (fm (Formula.enc φ)).ClosedBelow 0 := by simpa [Formula.dec_enc] using h
  rw [yNStar]
  simp only [h', ↓reduceDIte]
  congr 1
  exact Subtype.ext (Formula.dec_enc φ)

#print axioms Describability.yNStar_enc

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem yNStar_mem : yNStar ∈ H5N := by
  refine ⟨fun n hn => by simp [yNStar, hn], ?_⟩
  have : (fun σ : Sentence => yNStar (Formula.enc σ.1)) = yStar :=
    funext fun σ => yNStar_enc σ.1 σ.2
  rw [this]
  exact yStar_H5

#print axioms Describability.yNStar_mem

/-- In the paper: Proposition 13, first sentence, in indexed form: H5 = {y*}. -/
theorem prop13_singleton : H5N = {yNStar} := by
  ext y
  constructor
  · rintro ⟨hj, hy⟩
    have he := hy.eq_yStar
    funext n
    by_cases h : (fm n).ClosedBelow 0
    · have := congrFun he ⟨fm n, h⟩
      simp only [Formula.enc_dec] at this
      rw [this, yNStar]
      simp only [h, ↓reduceDIte]
    · rw [hj n h, yNStar]
      simp only [h, ↓reduceDIte]
  · rintro rfl
    exact yNStar_mem

#print axioms Describability.prop13_singleton

/-! ## The method refuting H5 -/

/-- The answer to the sentence `τ(m)` is already visible on the segment, and it is 1. -/
def seen (l : List (Bool × ℕ)) (τ : Formula) (m : ℕ) : Bool :=
  decide (enc (τ.inst 0 m) < l.length) && (ans l (enc (τ.inst 0 m))).1

/-- Conditions 4–5 for a sentence ∃x τ(x) with answer (t, w): whether they are violated on the
segment. -/
def exBad (l : List (Bool × ℕ)) (τ : Formula) (t : Bool) (w : ℕ) : Bool :=
  bif t then
    (decide (enc (τ.inst 0 w) < l.length) && !(ans l (enc (τ.inst 0 w))).1) ||
      (List.range (min w l.length)).any (seen l τ)
  else !decide (w = 0) || (List.range l.length).any (seen l τ)

/-- Whether some instance of the conditions concerning the n-th question is violated on the
segment. -/
def badAt (l : List (Bool × ℕ)) (n : ℕ) : Bool :=
  bif !(cb 0 (fm n)) then !decide (ans l n = (false, 0))
  else sel5 (tag (fm n))
    (!decide ((ans l n).1 = truthA (fm n)) || !decide ((ans l n).2 = 0))
    (!decide ((ans l n).1 = truthA (fm n)) || !decide ((ans l n).2 = 0))
    (!decide ((ans l n).1 = !(ans l (enc (c1 (fm n)))).1) || !decide ((ans l n).2 = 0))
    (!decide ((ans l n).1 = ((ans l (enc (cL (fm n)))).1 && (ans l (enc (cR (fm n)))).1)) ||
      !decide ((ans l n).2 = 0))
    (exBad l (c1 (fm n)) (ans l n).1 (ans l n).2)

/-- The method described in the proof of Proposition 13 of the paper: it says "no" if on the
segment some condition instance is violated all of whose coordinates lie within the segment. -/
def checkH5 (l : List (Bool × ℕ)) : Bool := (List.range l.length).any (badAt l)

/-! ### Computability -/

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem primrec_seen : Primrec fun p : (List (Bool × ℕ) × Formula) × ℕ => seen p.1.1 p.1.2 p.2 := by
  have hI : Primrec fun p : (List (Bool × ℕ) × Formula) × ℕ => enc (p.1.2.inst 0 p.2) :=
    primrec_enc.comp (primrec_inst.comp Primrec.snd
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const 0)))
  have hl : Primrec fun p : (List (Bool × ℕ) × Formula) × ℕ => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  exact hand.comp (Primrec.nat_lt.decide.comp hI (Primrec.list_length.comp hl))
    (Primrec.fst.comp (primrec_ans.comp hl hI))

#print axioms Describability.primrec_seen

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem primrec_exBad :
    Primrec fun p : (List (Bool × ℕ) × Formula) × (Bool × ℕ) => exBad p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hl : Primrec fun p : (List (Bool × ℕ) × Formula) × (Bool × ℕ) => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hτ : Primrec fun p : (List (Bool × ℕ) × Formula) × (Bool × ℕ) => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hw : Primrec fun p : (List (Bool × ℕ) × Formula) × (Bool × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
  have hnot : Primrec (fun a : Bool => !a) := Primrec.dom_bool _
  have hlen := Primrec.list_length.comp hl
  have hIw : Primrec fun p : (List (Bool × ℕ) × Formula) × (Bool × ℕ) =>
      enc (p.1.2.inst 0 p.2.2) :=
    primrec_enc.comp (primrec_inst.comp hw (Primrec.pair hτ (Primrec.const 0)))
  have hseen : Primrec₂ fun (p : (List (Bool × ℕ) × Formula) × (Bool × ℕ)) (m : ℕ) =>
      seen p.1.1 p.1.2 m :=
    primrec_seen.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.cond (Primrec.fst.comp Primrec.snd)
    (hor.comp (hand.comp (Primrec.nat_lt.decide.comp hIw hlen)
        (hnot.comp (Primrec.fst.comp (primrec_ans.comp hl hIw))))
      (Primrec.list_any (Primrec.list_range.comp (Primrec.nat_min.comp hw hlen)) hseen))
    (hor.comp (hnot.comp (Primrec.eq.decide.comp hw (Primrec.const 0)))
      (Primrec.list_any (Primrec.list_range.comp hlen) hseen))

#print axioms Describability.primrec_exBad

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem primrec_badAt : Primrec₂ badAt := by
  have hl : Primrec fun p : List (Bool × ℕ) × ℕ => p.1 := Primrec.fst
  have hφ : Primrec fun p : List (Bool × ℕ) × ℕ => fm p.2 := primrec_dec.comp Primrec.snd
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
  have hnot : Primrec (fun a : Bool => !a) := Primrec.dom_bool _
  have ha : Primrec fun p : List (Bool × ℕ) × ℕ => ans p.1 p.2 := primrec_ans.comp hl Primrec.snd
  have ht := Primrec.fst.comp ha
  have hw := Primrec.snd.comp ha
  have hw0 := hnot.comp (Primrec.eq.decide.comp hw (Primrec.const 0))
  have hcb : Primrec fun p : List (Bool × ℕ) × ℕ => cb 0 (fm p.2) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair hφ (Primrec.const 0))
  have hsub : ∀ {f : Formula → Formula}, Primrec f →
      Primrec fun p : List (Bool × ℕ) × ℕ => (ans p.1 (enc (f (fm p.2)))).1 :=
    fun hf => Primrec.fst.comp (primrec_ans.comp hl (primrec_enc.comp (hf.comp hφ)))
  have hatom : Primrec fun p : List (Bool × ℕ) × ℕ =>
      !decide ((ans p.1 p.2).1 = truthA (fm p.2)) || !decide ((ans p.1 p.2).2 = 0) :=
    hor.comp (hnot.comp (Primrec.eq.decide.comp ht (primrec_truthA.comp hφ))) hw0
  have hneg : Primrec fun p : List (Bool × ℕ) × ℕ =>
      !decide ((ans p.1 p.2).1 = !(ans p.1 (enc (c1 (fm p.2)))).1) ||
        !decide ((ans p.1 p.2).2 = 0) :=
    hor.comp (hnot.comp (Primrec.eq.decide.comp ht (hnot.comp (hsub primrec_c1)))) hw0
  have hand' : Primrec fun p : List (Bool × ℕ) × ℕ =>
      !decide ((ans p.1 p.2).1 = ((ans p.1 (enc (cL (fm p.2)))).1 &&
        (ans p.1 (enc (cR (fm p.2)))).1)) || !decide ((ans p.1 p.2).2 = 0) :=
    hor.comp (hnot.comp (Primrec.eq.decide.comp ht
      (hand.comp (hsub primrec_cL) (hsub primrec_cR)))) hw0
  have hex : Primrec fun p : List (Bool × ℕ) × ℕ =>
      exBad p.1 (c1 (fm p.2)) (ans p.1 p.2).1 (ans p.1 p.2).2 :=
    primrec_exBad.comp (Primrec.pair (Primrec.pair hl (primrec_c1.comp hφ)) ha)
  exact Primrec.cond (hnot.comp hcb)
    (hnot.comp (Primrec.eq.decide.comp ha (Primrec.const (false, 0))))
    (primrec_sel5 (primrec_tag.comp hφ) hatom hatom hneg hand' hex)

#print axioms Describability.primrec_badAt

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem primrec_checkH5 : Primrec checkH5 :=
  Primrec.list_any (Primrec.list_range.comp Primrec.list_length) primrec_badAt

#print axioms Describability.primrec_checkH5

/-! ### Soundness and completeness -/

/-- `P ↔ decide P = true`, with an arbitrary `Decidable` instance. -/
theorem decide_iff_self (P : Prop) [inst : Decidable P] : P ↔ @decide P inst = true := by
  cases h : @decide P inst with
  | false => simp only [Bool.false_eq_true, iff_false]; exact of_decide_eq_false h
  | true => simp only [iff_true]; exact of_decide_eq_true h

#print axioms Describability.decide_iff_self

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem badAt_ex (l : List (Bool × ℕ)) (τ : Formula) (hc : (ex τ).ClosedBelow 0) :
    badAt l (enc (ex τ)) = exBad l τ (ans l (enc (ex τ))).1 (ans l (enc (ex τ))).2 := by
  simp [badAt, dec_enc, (cb_iff 0 _).2 hc]

#print axioms Describability.badAt_ex

/-- On a segment of a behaviour in H5 no condition instance is violated. -/
theorem badAt_of_mem {y : ℕ → Bool × ℕ} (hy : y ∈ H5N) {L n : ℕ} (hn : n < L) :
    badAt (prefN y L) n = false := by
  obtain ⟨hj, h5⟩ := hy
  obtain ⟨φ, rfl⟩ : ∃ φ, n = enc φ := ⟨fm n, (enc_dec n).symm⟩
  by_cases hc : φ.ClosedBelow 0
  swap
  · have hcb : cb 0 φ = false := by
      cases h : cb 0 φ
      · rfl
      · exact absurd ((cb_iff 0 φ).1 h) hc
    have := hj (enc φ) (by simpa [dec_enc] using hc)
    simp [badAt, dec_enc, hcb, ans_pref y hn, this]
  have hcb : cb 0 φ = true := (cb_iff 0 φ).2 hc
  cases φ with
  | eq a b =>
    have ha := h5.atom ⟨_, hc⟩ trivial
    have hw := h5.w_zero ⟨_, hc⟩ (Or.inl id)
    simp only at ha hw
    simp [badAt, dec_enc, hcb, ans_pref y hn, truthA, hw]
    rw [Bool.eq_iff_iff, ha]
    simp only [Sentence.IsTrue, Formula.Sat, Term.evalZ]
    exact decide_iff_self _
  | lt a b =>
    have ha := h5.atom ⟨_, hc⟩ trivial
    have hw := h5.w_zero ⟨_, hc⟩ (Or.inl id)
    simp only at ha hw
    simp [badAt, dec_enc, hcb, ans_pref y hn, truthA, hw]
    rw [Bool.eq_iff_iff, ha]
    simp only [Sentence.IsTrue, Formula.Sat, Term.evalZ]
    exact decide_iff_self _
  | neg ρ =>
    have hρ : enc ρ < L := lt_trans (by simp [enc]; omega) hn
    have h2 := h5.neg ρ hc
    have hw := h5.w_zero ⟨_, hc⟩ (Or.inl id)
    simp only at h2 hw
    simp [badAt, dec_enc, hcb, ans_pref y hn, ans_pref y hρ, h2, hw]
  | and ρ π =>
    have hρ : enc ρ < L := lt_of_le_of_lt (by
      have := Nat.left_le_pair (enc ρ) (enc π); simp [enc]; omega) hn
    have hπ : enc π < L := lt_of_le_of_lt (by
      have := Nat.right_le_pair (enc ρ) (enc π); simp [enc]; omega) hn
    have h2 := h5.and ρ π hc
    have hw := h5.w_zero ⟨_, hc⟩ (Or.inl id)
    simp only at h2 hw
    simp [badAt, dec_enc, hcb, ans_pref y hn, ans_pref y hρ, ans_pref y hπ, h2, hw]
  | ex τ =>
    rw [badAt_ex _ _ hc, ans_pref y hn]
    cases ht : (y (enc (ex τ))).1
    · have hw : (y (enc (ex τ))).2 = 0 := h5.w_zero ⟨_, hc⟩ (Or.inr ht)
      have hf : ∀ m, (y (enc (τ.inst 0 m))).1 = false := h5.ex_false τ hc ht
      simp only [exBad, hw, Bool.cond_false, decide_true, Bool.not_true, Bool.false_or,
        List.any_eq_false, seen]
      intro m _
      by_cases hm : enc (τ.inst 0 m) < L
      · rw [ans_pref y (by simpa using hm), hf m]; simp
      · simp [hm]
    · have h1 : (y (enc (τ.inst 0 (y (enc (ex τ))).2))).1 = true := (h5.ex_true τ hc ht).1
      have h2 : ∀ m < (y (enc (ex τ))).2, (y (enc (τ.inst 0 m))).1 = false :=
        (h5.ex_true τ hc ht).2
      simp only [exBad, Bool.cond_true, Bool.or_eq_false_iff, List.any_eq_false, seen]
      refine ⟨?_, fun m hm => ?_⟩
      · by_cases hw : enc (τ.inst 0 (y (enc (ex τ))).2) < L
        · rw [ans_pref y (by simpa using hw), h1]; simp
        · simp [hw]
      · simp only [List.mem_range, length_prefN, lt_min_iff] at hm
        by_cases hm' : enc (τ.inst 0 m) < L
        · rw [ans_pref y (by simpa using hm'), h2 m hm.1]; simp
        · simp [hm']

#print axioms Describability.badAt_of_mem

/-- If no condition instance is violated on any segment, the behaviour is in H5. -/
theorem mem_of_badAt {y : ℕ → Bool × ℕ}
    (hM : ∀ L n, n < L → badAt (prefN y L) n = false) : y ∈ H5N := by
  have key : ∀ φ, badAt (prefN y (enc φ + 1)) (enc φ) = false :=
    fun φ => hM _ _ (Nat.lt_succ_self _)
  have hself : ∀ φ, ans (prefN y (enc φ + 1)) (enc φ) = y (enc φ) :=
    fun φ => ans_pref y (Nat.lt_succ_self _)
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the indices not coding a sentence
    have := hM (n + 1) n (Nat.lt_succ_self n)
    have hcb : cb 0 (fm n) = false := by
      cases h : cb 0 (fm n)
      · rfl
      · exact absurd ((cb_iff 0 _).1 h) hn
    simpa [badAt, hcb, ans_pref y (Nat.lt_succ_self n)] using this
  · -- condition 1
    rintro ⟨φ, hc⟩ hat
    have hcb := (cb_iff 0 φ).2 hc
    have := key φ
    cases φ with
    | eq a b =>
      simp [badAt, dec_enc, hcb, hself, truthA] at this
      show (y (enc (eq a b))).1 = true ↔ Formula.Sat ρ₀ (eq a b)
      rw [this.1]
      simp only [Formula.Sat, Term.evalZ]
      exact (decide_iff_self _).symm
    | lt a b =>
      simp [badAt, dec_enc, hcb, hself, truthA] at this
      show (y (enc (lt a b))).1 = true ↔ Formula.Sat ρ₀ (lt a b)
      rw [this.1]
      simp only [Formula.Sat, Term.evalZ]
      exact (decide_iff_self _).symm
    | neg _ => exact hat.elim
    | and _ _ => exact hat.elim
    | ex _ => exact hat.elim
  · -- condition 2
    intro ρ hc
    have := key (neg ρ)
    have hρ : enc ρ < enc (neg ρ) + 1 := by simp [enc]; omega
    simp [badAt, dec_enc, (cb_iff 0 _).2 hc, hself, ans_pref y hρ] at this
    exact this.1
  · -- condition 3
    intro ρ π hc
    have := key (and ρ π)
    have hρ : enc ρ < enc (and ρ π) + 1 := by
      have := Nat.left_le_pair (enc ρ) (enc π); simp [enc]; omega
    have hπ : enc π < enc (and ρ π) + 1 := by
      have := Nat.right_le_pair (enc ρ) (enc π); simp [enc]; omega
    simp [badAt, dec_enc, (cb_iff 0 _).2 hc, hself, ans_pref y hρ, ans_pref y hπ] at this
    exact this.1
  · -- condition 4, true case
    intro τ hc ht
    change (y (enc (ex τ))).1 = true at ht
    show (y (enc (τ.inst 0 (y (enc (ex τ))).2))).1 = true ∧
      ∀ m < (y (enc (ex τ))).2, (y (enc (τ.inst 0 m))).1 = false
    refine ⟨?_, fun m hm => ?_⟩
    · have h1 := hM (enc (ex τ) + enc (τ.inst 0 (y (enc (ex τ))).2) + 1) (enc (ex τ))
        (by omega)
      rw [badAt_ex _ _ hc, ans_pref y (by omega), ht] at h1
      simp only [exBad, Bool.cond_true, Bool.or_eq_false_iff] at h1
      have h1 := h1.1
      rw [ans_pref y (by omega)] at h1
      simpa using h1
    · have h2 := hM (enc (ex τ) + enc (τ.inst 0 m) + m + 1) (enc (ex τ)) (by omega)
      rw [badAt_ex _ _ hc, ans_pref y (by omega), ht] at h2
      simp only [exBad, Bool.cond_true, Bool.or_eq_false_iff, List.any_eq_false] at h2
      have h2 := h2.2 m (by simp only [List.mem_range, length_prefN]; omega)
      simp only [seen, length_prefN] at h2
      rw [ans_pref y (by omega)] at h2
      simp at h2
      exact h2 (by omega)
  · -- condition 4, false case
    intro τ hc hf m
    change (y (enc (ex τ))).1 = false at hf
    show (y (enc (τ.inst 0 m))).1 = false
    have h2 := hM (enc (ex τ) + enc (τ.inst 0 m) + m + 1) (enc (ex τ)) (by omega)
    rw [badAt_ex _ _ hc, ans_pref y (by omega), hf] at h2
    simp only [exBad, Bool.cond_false, Bool.or_eq_false_iff, List.any_eq_false] at h2
    have h2 := h2.2 m (by simp only [List.mem_range, length_prefN]; omega)
    simp only [seen, length_prefN] at h2
    rw [ans_pref y (by omega)] at h2
    simp at h2
    exact h2 (by omega)
  · -- condition 5
    rintro ⟨φ, hc⟩ hσ
    have hcb := (cb_iff 0 φ).2 hc
    have := key φ
    show (y (enc φ)).2 = 0
    cases φ with
    | ex τ =>
      rcases hσ with hσ | hσ
      · exact absurd trivial hσ
      · change (y (enc (ex τ))).1 = false at hσ
        rw [badAt_ex _ _ hc, hself, hσ] at this
        simp only [exBad, Bool.cond_false, Bool.or_eq_false_iff] at this
        simpa using this.1
    | eq a b => simp [badAt, dec_enc, hcb, hself] at this; exact this.2
    | lt a b => simp [badAt, dec_enc, hcb, hself] at this; exact this.2
    | neg ρ =>
      have hρ : enc ρ < enc (neg ρ) + 1 := by simp [enc]; omega
      simp [badAt, dec_enc, hcb, hself, ans_pref y hρ] at this
      exact this.2
    | and ρ π =>
      have hρ : enc ρ < enc (and ρ π) + 1 := by
        have := Nat.left_le_pair (enc ρ) (enc π); simp [enc]; omega
      have hπ : enc π < enc (and ρ π) + 1 := by
        have := Nat.right_le_pair (enc ρ) (enc π); simp [enc]; omega
      simp [badAt, dec_enc, hcb, hself, ans_pref y hρ, ans_pref y hπ] at this
      exact this.2

#print axioms Describability.mem_of_badAt

/-- The method says "no" at some point exactly on the behaviours outside H5. -/
theorem not_mem_H5N_iff (y : ℕ → Bool × ℕ) : y ∉ H5N ↔ ∃ L, checkH5 (prefN y L) = true := by
  constructor
  · intro hy
    by_contra h
    push Not at h
    refine hy (mem_of_badAt fun L n hn => ?_)
    have := h L
    simp only [checkH5, Bool.not_eq_true, List.any_eq_false, length_prefN, List.mem_range] at this
    simpa using this n hn
  · rintro ⟨L, hL⟩ hy
    simp only [checkH5, List.any_eq_true, length_prefN, List.mem_range] at hL
    obtain ⟨n, hn, hb⟩ := hL
    rw [badAt_of_mem hy hn] at hb
    exact Bool.noConfusion hb

#print axioms Describability.not_mem_H5N_iff

/-- In the paper: Proposition 13, "H5 is effectively surely refutable". The method is the one
described in the proof: it rejects an initial segment if some condition instance is violated all
of whose coordinates lie within the segment (`checkH5`, primitive recursive). -/
theorem prop13_refutable : EffSurelyRefutableN H5N :=
  ⟨checkH5, primrec_checkH5.to_comp, not_mem_H5N_iff⟩

#print axioms Describability.prop13_refutable

/-! ## H5 excludes all machines ⇔ χ_TA is not computable -/

open Classical in
/-- The characteristic function of true arithmetic: whether the n-th formula is a true sentence. -/
noncomputable def chiTA (n : ℕ) : Bool := decide ((fm n).ClosedBelow 0 ∧ Formula.Sat ρ₀ (fm n))

/-- The t-coordinates of a behaviour in H5 are exactly the values of χ_TA (the last paragraph of
the proof of Proposition 13: Φ reads off the coordinates tₙ). -/
theorem fst_of_mem {y : ℕ → Bool × ℕ} (hy : y ∈ H5N) (n : ℕ) : (y n).1 = chiTA n := by
  classical
  by_cases h : (fm n).ClosedBelow 0
  · have := hy.2.t_iff_isTrue ⟨fm n, h⟩
    simp only [Formula.enc_dec] at this
    rw [Bool.eq_iff_iff, this]
    simp [chiTA, h, Sentence.IsTrue]
  · rw [hy.1 n h]
    simp [chiTA, h]

#print axioms Describability.fst_of_mem

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem chiTA_enc {φ : Formula} (h : φ.ClosedBelow 0) :
    chiTA (enc φ) = true ↔ Formula.Sat ρ₀ φ := by
  simp [chiTA, dec_enc, h]

#print axioms Describability.chiTA_enc

/-- The condition of the search for the least witness: if the n-th formula is not a true
∃-sentence, the search already halts at m = 0. -/
noncomputable def wPred (n m : ℕ) : Bool :=
  !(decide (tag (fm n) = 4) && chiTA n) || chiTA (enc ((c1 (fm n)).inst 0 m))

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem wPred_ex (n : ℕ) : ∃ m, wPred n m = true := by
  cases hg : (decide (tag (fm n) = 4) && chiTA n)
  · exact ⟨0, by simp [wPred, hg]⟩
  · obtain ⟨φ, rfl⟩ : ∃ φ, n = enc φ := ⟨fm n, (enc_dec n).symm⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, dec_enc] at hg
    cases φ with
    | ex τ =>
      have hc : (ex τ).ClosedBelow 0 := by
        by_contra h; simp [chiTA, dec_enc, h] at hg
      obtain ⟨m, hm⟩ := (Sentence.isTrue_ex τ hc).1 ((chiTA_enc hc).1 hg.2)
      refine ⟨m, ?_⟩
      simp only [wPred, Bool.or_eq_true]
      right
      simpa [dec_enc, chiTA_enc (closedBelow_inst m hc), Sentence.IsTrue, Sentence.exInst] using hm
    | _ => simp at hg

#print axioms Describability.wPred_ex

/-- If χ_TA is computable, then so is y* (obtained by searching for the least witness). -/
theorem computable_yNStar (h : Computable chiTA) : Computable yNStar := by
  classical
  have hp : Computable₂ wPred := by
    have hφ : Computable fun p : ℕ × ℕ => fm p.1 := (primrec_dec.comp Primrec.fst).to_comp
    have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
    have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
    have hnot : Computable (fun a : Bool => !a) := (Primrec.dom_bool _).to_comp
    exact hor.comp (hnot.comp (hand.comp
      ((Primrec.eq.decide.comp (primrec_tag.comp (primrec_dec.comp Primrec.fst))
        (Primrec.const 4)).to_comp) (h.comp Computable.fst)))
      (h.comp ((primrec_enc.comp (primrec_inst.comp Primrec.snd (Primrec.pair
        (primrec_c1.comp (primrec_dec.comp Primrec.fst)) (Primrec.const 0)))).to_comp))
  -- the search
  have hw : Computable fun n => Nat.find (wPred_ex n) := by
    have := Partrec.rfind (p := fun n m => Part.some (wPred n m)) hp.partrec.to₂
    refine this.of_eq fun n => ?_
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩)
    · simpa using Nat.find_spec (wPred_ex n)
    · simpa using Nat.find_min (wPred_ex n) hm
  have hg : Computable fun n => (decide (tag (fm n) = 4) && chiTA n) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp
      ((Primrec.eq.decide.comp (primrec_tag.comp primrec_dec) (Primrec.const 4)).to_comp) h
  refine (Computable.pair h (Computable.cond hg hw (Computable.const 0))).of_eq fun n => ?_
  obtain ⟨φ, rfl⟩ : ∃ φ, n = enc φ := ⟨fm n, (enc_dec n).symm⟩
  by_cases hc : φ.ClosedBelow 0
  swap
  · have : chiTA (enc φ) = false := by simp [chiTA, dec_enc, hc]
    simp [yNStar, dec_enc, hc, this]
  rw [yNStar_enc φ hc]
  refine Prod.ext ?_ ?_
  · simp only [yStar]
    rw [Bool.eq_iff_iff, chiTA_enc hc]
    simp only [Sentence.IsTrue]
    exact decide_iff_self _
  · simp only [yStar]
    cases φ with
    | ex τ =>
      simp only [wStar, fm, dec_enc, tag_ex, decide_true, Bool.true_and]
      by_cases hs : ∃ m, Sentence.IsTrue (Sentence.exInst τ hc m)
      · have ht : chiTA (enc (ex τ)) = true :=
          (chiTA_enc hc).2 ((Sentence.isTrue_ex τ hc).2 hs)
        simp only [hs, ↓reduceDIte, ht, Bool.cond_true]
        have key : ∀ m, wPred (enc (ex τ)) m = true ↔ Sentence.IsTrue (Sentence.exInst τ hc m) := by
          intro m
          simp [wPred, dec_enc, ht, chiTA_enc (closedBelow_inst m hc), Sentence.IsTrue,
            Sentence.exInst]
        apply le_antisymm
        · exact Nat.find_min' _ ((key _).2 (Nat.find_spec hs))
        · exact Nat.find_min' _ ((key _).1 (Nat.find_spec (wPred_ex _)))
      · have ht : chiTA (enc (ex τ)) = false := by
          cases h' : chiTA (enc (ex τ))
          · rfl
          · exact absurd ((Sentence.isTrue_ex τ hc).1 ((chiTA_enc hc).1 h')) hs
        simp [hs, ht]
    | _ => simp [wStar, dec_enc]

#print axioms Describability.computable_yNStar

/-- In the paper: Proposition 13, "H5 excludes all machines", in exact form: H5 excludes all
machines iff χ_TA is not computable. The paper obtains the right-hand side from Tarski's (1936)
theorem; the proof of the right-hand side (via the representability of computable functions) is
in the file `Arith.lean` (`chiTA_not_computable`), together with the unconditional form
(`prop13_excludes`). -/
theorem prop13_excludes_iff : ExcludesMachinesN H5N ↔ ¬ Computable chiTA := by
  constructor
  · intro hex hc
    exact hex yNStar yNStar_mem (computable_yNStar hc)
  · intro hT y hy hc
    exact hT ((Computable.fst.comp hc).of_eq (fst_of_mem hy))

#print axioms Describability.prop13_excludes_iff

/-! ## Certification format and part (a) of Theorem 14 -/

/-- Turing functional in initial-segment form: `Φ l n = some v` if the machine, using the
segment `l` as an oracle, outputs `v` on input `n` within `|l|` steps. Φ^y(n) = v means that
for the first L such that Φ(y↾L, n) is defined, it gives `v`. This is the usual description
by the "use" principle: every oracle machine can be written in this form and vice versa. -/
def Outputs {α : Type*} (Φ : List α → ℕ → Option ℕ) (y : ℕ → α) (n v : ℕ) : Prop :=
  ∃ L, Φ (prefN y L) n = some v ∧ ∀ L' < L, Φ (prefN y L') n = none

/-- Φ^y(n) is single-valued. -/
theorem Outputs.unique {α : Type*} {Φ : List α → ℕ → Option ℕ} {y : ℕ → α} {n v v' : ℕ}
    (h : Outputs Φ y n v) (h' : Outputs Φ y n v') : v = v' := by
  obtain ⟨L, hL, hlt⟩ := h
  obtain ⟨L', hL', hlt'⟩ := h'
  rcases lt_trichotomy L L' with hc | rfl | hc
  · rw [hlt' L hc] at hL; cases hL
  · rw [hL] at hL'; exact Option.some.inj hL'
  · rw [hlt L' hc] at hL'; cases hL'

#print axioms Describability.Outputs.unique

/-- The paper's definition: (Φ, H) is a certification format of f if Φ is a Turing functional,
H is nonempty, and for every y ∈ H, Φ^y is total and Φ^y = f. -/
def CertFormat {α : Type*} [Primcodable α] (f : ℕ → ℕ) (Φ : List α → ℕ → Option ℕ)
    (H : Set (ℕ → α)) : Prop :=
  Computable₂ Φ ∧ H.Nonempty ∧ ∀ y ∈ H, ∀ n, Outputs Φ y n (f n)

/-- The functional reading off the coordinate tₙ. -/
def ΦTA (l : List (Bool × ℕ)) (n : ℕ) : Option ℕ :=
  bif decide (n < l.length) then some (bif (ans l n).1 then 1 else 0) else none

/-- In the paper: Proposition 13, last sentence: χ_TA has an effectively surely refutable
certification format (here χ_TA as a 0–1 valued function ℕ → ℕ). -/
theorem prop13_format :
    CertFormat (fun n => bif chiTA n then 1 else 0) ΦTA H5N ∧ EffSurelyRefutableN H5N := by
  refine ⟨⟨?_, ⟨yNStar, yNStar_mem⟩, fun y hy n => ⟨n + 1, ?_, fun L' hL' => ?_⟩⟩,
    prop13_refutable⟩
  · have hlt : Primrec fun p : List (Bool × ℕ) × ℕ => decide (p.2 < p.1.length) :=
      Primrec.nat_lt.decide.comp Primrec.snd (Primrec.list_length.comp Primrec.fst)
    exact (Primrec.cond hlt (Primrec.option_some.comp (Primrec.cond
      (Primrec.fst.comp (primrec_ans.comp Primrec.fst Primrec.snd)) (Primrec.const 1)
      (Primrec.const 0))) (Primrec.const none)).to_comp
  · simp [ΦTA, ans_pref y (Nat.lt_succ_self n), fst_of_mem hy]
  · simp [ΦTA]; omega

#print axioms Describability.prop13_format

/-- Arithmetical function: its graph is definable without parameters in the language of
arithmetic (φ(x, z) with two free variables; x is the variable with de Bruijn index 0, z the one
with index 1; φ(n̄, m̄) = `(φ.inst 1 m).inst 0 n`). -/
def ArithmeticFn (f : ℕ → ℕ) : Prop :=
  ∃ φ : Formula, φ.ClosedBelow 2 ∧ ∀ n m, f n = m ↔ Formula.Sat (scons n (scons m ρ₀)) φ

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem insertAt_zero (m : ℕ) (ρ : ℕ → ℕ) : insertAt 0 m ρ = scons m ρ := by
  funext i
  cases i <;> simp [insertAt, scons]

#print axioms Describability.insertAt_zero

/-- The truth of φ(n̄, m̄). -/
theorem sat_inst2 (φ : Formula) (n m : ℕ) :
    Formula.Sat ρ₀ ((φ.inst 1 m).inst 0 n) ↔ Formula.Sat (scons n (scons m ρ₀)) φ := by
  rw [sat_inst, sat_inst, insertAt_zero, ← insertAt_zero m ρ₀, insertAt_succ_scons]

#print axioms Describability.sat_inst2

/-- The functional of 14(a): Φ^y(n) is the least m for which the answer to the sentence φ(n̄, m̄)
is 1. -/
def ΦA (φ : Formula) (l : List (Bool × ℕ)) (n : ℕ) : Option ℕ :=
  bif decide ((List.range l.length).findIdx (fun m =>
      decide (enc ((φ.inst 1 m).inst 0 n) < l.length) &&
        (ans l (enc ((φ.inst 1 m).inst 0 n))).1) < l.length)
  then some ((List.range l.length).findIdx (fun m =>
      decide (enc ((φ.inst 1 m).inst 0 n) < l.length) &&
        (ans l (enc ((φ.inst 1 m).inst 0 n))).1))
  else none

-- Auxiliary lemma for Proposition 13 and Theorem 14(a); no separate counterpart in the paper (formalization tool).
theorem computable_ΦA (φ : Formula) : Computable₂ (ΦA φ) := by
  have hc : Primrec fun q : (List (Bool × ℕ) × ℕ) × ℕ => enc ((φ.inst 1 q.2).inst 0 q.1.2) :=
    primrec_enc.comp (primrec_inst.comp (Primrec.snd.comp Primrec.fst) (Primrec.pair
      (primrec_inst.comp Primrec.snd (Primrec.const (φ, 1)))
      (Primrec.const 0)))
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hp : Primrec₂ fun (p : List (Bool × ℕ) × ℕ) (m : ℕ) =>
      decide (enc ((φ.inst 1 m).inst 0 p.2) < p.1.length) &&
        (ans p.1 (enc ((φ.inst 1 m).inst 0 p.2))).1 :=
    hand.comp (Primrec.nat_lt.decide.comp hc (Primrec.list_length.comp
      (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (primrec_ans.comp (Primrec.fst.comp Primrec.fst) hc))
  have hi := Primrec.list_findIdx (Primrec.list_range.comp (Primrec.list_length.comp
    Primrec.fst)) hp
  exact (Primrec.cond (Primrec.nat_lt.decide.comp hi (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp hi) (Primrec.const none)).to_comp

#print axioms Describability.computable_ΦA

/-- In the paper: Theorem 14(a). Every arithmetical f has a certification format in which H is
effectively surely refutable: H = H5, and Φ^y(n) is the least m for which the answer to the
sentence φ(n̄, m̄) is 1. -/
theorem thm14a {f : ℕ → ℕ} (hf : ArithmeticFn f) :
    ∃ Φ : List (Bool × ℕ) → ℕ → Option ℕ, CertFormat f Φ H5N ∧ EffSurelyRefutableN H5N := by
  obtain ⟨φ, hφ, hdef⟩ := hf
  refine ⟨ΦA φ, ⟨computable_ΦA φ, ⟨yNStar, yNStar_mem⟩, fun y hy n => ?_⟩, prop13_refutable⟩
  -- the code of the sentence φ(n̄, m̄) and its answer
  set c : ℕ → ℕ := fun m => enc ((φ.inst 1 m).inst 0 n) with hcdef
  have hclosed : ∀ m, ((φ.inst 1 m).inst 0 n).ClosedBelow 0 :=
    fun m => closedBelow_inst n (closedBelow_inst m hφ)
  have hans : ∀ m, (y (c m)).1 = true ↔ f n = m := by
    intro m
    rw [fst_of_mem hy, hcdef, chiTA_enc (hclosed m), sat_inst2, hdef]
  -- the value of findIdx on a segment of length L
  have hP : ∀ L m, (decide (c m < L) && (ans (prefN y L) (c m)).1) = true ↔
      c m < L ∧ f n = m := by
    intro L m
    by_cases hm : c m < L
    · simp [hm, ans_pref y hm, hans]
    · simp [hm]
  have hfind : ∀ L, (List.range L).findIdx (fun m =>
      decide (c m < L) && (ans (prefN y L) (c m)).1) =
        if f n < L ∧ c (f n) < L then f n else L := by
    intro L
    split_ifs with h
    · rw [List.findIdx_eq (by simpa using h.1)]
      simp only [List.getElem_range]
      refine ⟨(hP L _).2 ⟨h.2, rfl⟩, fun j hj => ?_⟩
      cases hb : (decide (c j < L) && (ans (prefN y L) (c j)).1)
      · rfl
      · have := ((hP L j).1 hb).2; omega
    · have := List.findIdx_eq_length (p := fun m =>
        decide (c m < L) && (ans (prefN y L) (c m)).1) (xs := List.range L)
      rw [List.length_range] at this
      refine this.2 fun m hm => ?_
      cases hb : (decide (c m < L) && (ans (prefN y L) (c m)).1)
      · rfl
      · obtain ⟨h1, rfl⟩ := (hP L m).1 hb
        exact absurd ⟨List.mem_range.1 hm, h1⟩ h
  have hΦ : ∀ L, ΦA φ (prefN y L) n = if f n < L ∧ c (f n) < L then some (f n) else none := by
    intro L
    have := hfind L
    simp only [ΦA, length_prefN]
    rw [← hcdef] at *
    rw [this]
    split_ifs with h <;> simp [h]
  refine ⟨max (f n) (c (f n)) + 1, ?_, fun L' hL' => ?_⟩
  · rw [hΦ]
    split_ifs with h
    · rfl
    · omega
  · rw [hΦ]
    split_ifs with h
    · omega
    · rfl

#print axioms Describability.thm14a

/-! ## Sanity checks (the notions are non-vacuous) -/

/-- The identity is arithmetical: its graph is defined by the formula x = z. -/
theorem arithmeticFn_id : ArithmeticFn id :=
  ⟨.eq (.var 0) (.var 1), by simp [Formula.ClosedBelow, Term.ClosedBelow], fun n m => by
    simp [Formula.Sat, Term.eval, scons]⟩

#print axioms Describability.arithmeticFn_id

/-- Hence 14(a) also gives a format for the identity. -/
theorem thm14a_id : ∃ Φ : List (Bool × ℕ) → ℕ → Option ℕ, CertFormat id Φ H5N :=
  (thm14a arithmeticFn_id).imp fun _ h => h.1

#print axioms Describability.thm14a_id

/-- H5 is a genuine restriction: the all-(false, 0) behaviour is not in it, because the sentence
with code 0 (0 = 0) is true. The method notices this already after the first answer. -/
theorem const_not_mem_H5N : (fun _ => (false, 0)) ∉ H5N ∧
    checkH5 (prefN (fun _ => (false, 0)) 1) = true := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · simp only [checkH5, length_prefN, List.range_one, List.any_cons, List.any_nil, Bool.or_false]
    change badAt (prefN _ 1) (enc (.eq .zero .zero)) = true
    simp [badAt, dec_enc, Formula.cb, Term.cb, truthA, Term.evalZ, Term.eval]
    left
    rw [ans_pref _ (show enc (.eq .zero .zero) < 1 from Nat.zero_lt_one)]
  have := fst_of_mem h (enc (.eq .zero .zero))
  have hc : (Formula.eq .zero .zero).ClosedBelow 0 := by
    simp [Formula.ClosedBelow, Term.ClosedBelow]
  have ht := (chiTA_enc hc).2 (by simp [Formula.Sat, Term.eval])
  rw [ht] at this
  exact Bool.noConfusion this

#print axioms Describability.const_not_mem_H5N

end Describability
