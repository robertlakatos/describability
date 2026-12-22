import Describability.Hyp1

/-!
# Corollary 15: the index set of computable well-orderings (W)

In the paper: Corollary 15: "Let W denote the set of indices e for which the binary relation
computed by φ_e is a well-ordering. W is not hyperarithmetic (Sacks, 1990), hence the ability
of the agent to recognize which computable orderings are well-orderings has no effectively surely
refutable or verifiable-in-the-limit version in any certification format."

**Proof (the paper cites it; here the standard argument).**
1. There is a universal Σ¹₁ set U (`sigma11_universal`), hence the diagonal set
   D = {n | (n, n) ∉ U} is not Σ¹₁ (`not_sigma11_Dg`).
2. n ∈ D exactly when the computable tree Tₙ has no infinite branch.
3. The Kleene–Brouwer ordering on Tₙ is a computable linear ordering, and it is a well-ordering
   exactly when Tₙ has no infinite branch (`wf_iff_no_path`). So there is a computable eN
   with n ∈ D ⇔ eN(n) ∈ W.
4. If W were Σ¹₁, then so would be D. Hence W is not Σ¹₁, thus not Δ¹₁ either (not
   hyperarithmetic), and by Theorem 14(b) χ_W has no certification format with a Σ¹₁ hypothesis.
-/

namespace Describability

open Nat.Partrec (Code)

/-! ## Universal Σ¹₁ set -/

/-- The universal matrix: the program with code e = p.1 nowhere outputs 0 ("false") within |l|
steps on the inputs (n, ⌜l↾k⌝) (k ≤ |l|). -/
def uB (p : ℕ × ℕ) (l : List ℕ) : Bool :=
  (List.range (l.length + 1)).all fun k => (List.range (l.length + 1)).all fun s =>
    !decide (Code.evaln s (Denumerable.ofNat Code p.1)
      (Nat.pair p.2 (Encodable.encode (l.take k))) = some 0)

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem primrec_uB : Primrec₂ uB := by
  let D := (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ
  have hev : Primrec fun d : D => Code.evaln d.2 (Denumerable.ofNat Code d.1.1.1.1)
      (Nat.pair d.1.1.1.2 (Encodable.encode (d.1.1.2.take d.1.2))) := by
    have h1 : Primrec fun d : D => Denumerable.ofNat Code d.1.1.1.1 :=
      (Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have h2 : Primrec fun d : D => Nat.pair d.1.1.1.2 (Encodable.encode (d.1.1.2.take d.1.2)) :=
      Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.encode.comp (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    exact Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd h1) h2)
  have hin : Primrec fun d : D => !decide (Code.evaln d.2 (Denumerable.ofNat Code d.1.1.1.1)
      (Nat.pair d.1.1.1.2 (Encodable.encode (d.1.1.2.take d.1.2))) = some 0) :=
    Primrec.not.comp (Primrec.eq.decide.comp hev (Primrec.const (some 0)))
  have hr : Primrec fun c : ((ℕ × ℕ) × List ℕ) × ℕ => List.range (c.1.2.length + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
  have hinner : Primrec fun c : ((ℕ × ℕ) × List ℕ) × ℕ =>
      (List.range (c.1.2.length + 1)).all fun s => !decide (Code.evaln s
        (Denumerable.ofNat Code c.1.1.1) (Nat.pair c.1.1.2 (Encodable.encode (c.1.2.take c.2)))
          = some 0) :=
    Primrec.list_all hr hin.to₂
  have hr' : Primrec fun c : (ℕ × ℕ) × List ℕ => List.range (c.2.length + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
  exact Primrec.list_all hr' hinner.to₂

#print axioms Describability.primrec_uB

/-- The universal Σ¹₁ set: (e, n) ∈ U ⇔ ∃z ∀k uB((e, n), z↾k). -/
def U : Set (ℕ × ℕ) := {p | ∃ z : ℕ → ℕ, ∀ k, uB p (prefN z k) = true}

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem uB_all_iff (p : ℕ × ℕ) (z : ℕ → ℕ) :
    (∀ k, uB p (prefN z k) = true) ↔ ∀ k s, Code.evaln s (Denumerable.ofNat Code p.1)
      (Nat.pair p.2 (Encodable.encode (prefN z k))) ≠ some 0 := by
  simp only [uB, List.all_eq_true, List.mem_range, length_prefN, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h k s
    have := h (k + s) k (by omega) s (by omega)
    rwa [take_prefN z (by omega)] at this
  · intro h K k hk s _
    rw [take_prefN z (by omega)]
    exact h k s

#print axioms Describability.uB_all_iff

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem uB_take (p : ℕ × ℕ) (σ : List ℕ) (j : ℕ) (h : uB p σ = true) :
    uB p (σ.take j) = true := by
  simp only [uB, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, List.length_take] at h ⊢
  intro k hk s hs
  rw [List.take_take, show min k j = k by omega]
  exact h k (by omega) s (by omega)

#print axioms Describability.uB_take

-- Auxiliary lemma for Corollary 15 (universal Σ¹₁ set; a standard fact, not stated in the paper); no separate counterpart in the paper (formalization tool).
/-- U is universal: for every Σ¹₁ set A ⊆ ℕ there is an e with A = {n | (e, n) ∈ U}. -/
theorem sigma11_universal {A : Set ℕ} (hA : Sigma11 A) : ∃ e, ∀ n, n ∈ A ↔ (e, n) ∈ U := by
  obtain ⟨B, hB, hBA⟩ := hA
  let F : ℕ → ℕ := fun x =>
    bif B x.unpair.1 (Denumerable.ofNat (List ℕ) x.unpair.2) then 1 else 0
  have hF : Computable F := by
    have h1 : Computable fun x : ℕ => x.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
    have h2 : Computable fun x : ℕ => Denumerable.ofNat (List ℕ) x.unpair.2 :=
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)).to_comp
    have h3 := hB.comp h1 h2
    exact (Computable.cond h3 (Computable.const 1) (Computable.const 0) :)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨Encodable.encode c, fun n => ?_⟩
  have key : ∀ l : List ℕ, (∀ s, Code.evaln s c (Nat.pair n (Encodable.encode l)) ≠ some 0) ↔
      B n l = true := by
    intro l
    have hev : c.eval (Nat.pair n (Encodable.encode l)) = Part.some (bif B n l then 1 else 0) := by
      rw [hc]
      simp [F, Denumerable.ofNat_encode]
    constructor
    · intro h
      by_contra hb
      simp only [Bool.not_eq_true] at hb
      have h0 : (0 : ℕ) ∈ c.eval (Nat.pair n (Encodable.encode l)) := by
        rw [hev, hb]; exact Part.mem_some 0
      obtain ⟨s, hs⟩ := Code.evaln_complete.1 h0
      exact h s (Option.mem_def.1 hs)
    · intro hb s hs
      have h0 := Code.evaln_sound (Option.mem_def.2 hs)
      rw [hev, hb] at h0
      exact absurd (Part.mem_some_iff.1 h0) (by simp)
  rw [hBA n]
  simp only [U, Set.mem_ofPred_eq]
  refine exists_congr fun z => ?_
  rw [uB_all_iff]
  simp only [Denumerable.ofNat_encode]
  constructor
  · intro h k s
    exact (key _).2 (h k) s
  · intro h k
    exact (key _).1 (h k)

#print axioms Describability.sigma11_universal

/-- The diagonal set. -/
def Dg : Set ℕ := {n | (n, n) ∉ U}

-- Auxiliary lemma for Corollary 15 (diagonal argument); no separate counterpart in the paper (formalization tool).
/-- The diagonal set is not Σ¹₁ (Cantor's diagonal argument). -/
theorem not_sigma11_Dg : ¬ Sigma11 Dg := by
  intro h
  obtain ⟨e, he⟩ := sigma11_universal h
  have := he e
  simp only [Dg, Set.mem_ofPred_eq] at this
  tauto

#print axioms Describability.not_sigma11_Dg

/-! ## The Kleene–Brouwer ordering -/

/-- One step of the comparison. -/
def kbStep (q : ℕ × ℕ) (acc : Bool) : Bool := decide (q.1 < q.2) || (decide (q.1 = q.2) && acc)

/-- The Kleene–Brouwer ordering: σ <_KB τ if σ is a proper extension of τ, or at the first
position where they differ the value of σ is smaller. -/
def kb (σ τ : List ℕ) : Bool :=
  ((List.range (min σ.length τ.length)).map fun i => (σ.getD i 0, τ.getD i 0)).foldr kbStep
    (decide (τ.length < σ.length))

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_nil_left (τ : List ℕ) : kb [] τ = false := by simp [kb]

#print axioms Describability.kb_nil_left

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_cons_nil (a : ℕ) (s : List ℕ) : kb (a :: s) [] = true := by simp [kb]

#print axioms Describability.kb_cons_nil

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_cons_cons (a b : ℕ) (s t : List ℕ) :
    kb (a :: s) (b :: t) = (decide (a < b) || (decide (a = b) && kb s t)) := by
  simp only [kb, List.length_cons, Nat.add_min_add_right, List.range_succ_eq_map, List.map_cons,
    List.map_map, List.foldr_cons]
  simp only [kbStep, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero,
    Nat.add_lt_add_iff_right]

#print axioms Describability.kb_cons_cons

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem primrec_kb : Primrec₂ kb := by
  have hstep : Primrec₂ fun (_ : List ℕ × List ℕ) (q : (ℕ × ℕ) × Bool) => kbStep q.1 q.2 := by
    have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
    have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    exact hor.comp (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (hand.comp (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd))
  have hl : Primrec fun p : List ℕ × List ℕ =>
      (List.range (min p.1.length p.2.length)).map fun i => (p.1.getD i 0, p.2.getD i 0) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_min.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
      (Primrec.pair ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  have hb : Primrec fun p : List ℕ × List ℕ => decide (p.2.length < p.1.length) :=
    Primrec.nat_lt.decide.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)
  exact (Primrec.list_foldr hl hb hstep).of_eq fun p => rfl

#print axioms Describability.primrec_kb

/-- The key of the ordering: σ ↦ σ ++ [⊤] in the lexicographic ordering of words over ℕ ∪ {⊤}. -/
def kbKey (σ : List ℕ) : List (WithTop ℕ) := σ.map WithTop.some ++ [⊤]

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_iff (σ τ : List ℕ) : kb σ τ = true ↔ kbKey σ < kbKey τ := by
  induction σ generalizing τ with
  | nil =>
    cases τ with
    | nil => simp [kb_nil_left, kbKey]
    | cons b t => simp [kb_nil_left, kbKey, List.cons_lt_cons_iff]
  | cons a s ih =>
    cases τ with
    | nil => simp [kb_cons_nil, kbKey, List.cons_lt_cons_iff]
    | cons b t =>
      rw [kb_cons_cons]
      have : kbKey (a :: s) = (a : WithTop ℕ) :: kbKey s := by simp [kbKey]
      have h2 : kbKey (b :: t) = (b : WithTop ℕ) :: kbKey t := by simp [kbKey]
      rw [this, h2, List.cons_lt_cons_iff, ← ih]
      simp

#print axioms Describability.kb_iff

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kbKey_inj {σ τ : List ℕ} (h : kbKey σ = kbKey τ) : σ = τ := by
  unfold kbKey at h
  have h' := List.append_cancel_right h
  exact List.map_injective_iff.2 WithTop.coe_injective h'

#print axioms Describability.kbKey_inj

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_irrefl (σ : List ℕ) : kb σ σ = false := by
  cases h : kb σ σ
  · rfl
  · exact absurd ((kb_iff σ σ).1 h) (lt_irrefl _)

#print axioms Describability.kb_irrefl

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_asymm {σ τ : List ℕ} (h : kb σ τ = true) : kb τ σ = false := by
  cases h' : kb τ σ
  · rfl
  · exact absurd ((kb_iff σ τ).1 h) (lt_asymm ((kb_iff τ σ).1 h'))

#print axioms Describability.kb_asymm

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_trans {σ τ ρ : List ℕ} (h1 : kb σ τ = true) (h2 : kb τ ρ = true) : kb σ ρ = true :=
  (kb_iff σ ρ).2 (lt_trans ((kb_iff σ τ).1 h1) ((kb_iff τ ρ).1 h2))

#print axioms Describability.kb_trans

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_total {σ τ : List ℕ} (h : σ ≠ τ) : kb σ τ = true ∨ kb τ σ = true := by
  rcases lt_trichotomy (kbKey σ) (kbKey τ) with h1 | h1 | h1
  · exact Or.inl ((kb_iff σ τ).2 h1)
  · exact absurd (kbKey_inj h1) h
  · exact Or.inr ((kb_iff τ σ).2 h1)

#print axioms Describability.kb_total

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_append (p : List ℕ) {ρ : List ℕ} (hρ : ρ ≠ []) : kb (p ++ ρ) p = true := by
  induction p with
  | nil =>
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hρ
    exact kb_cons_nil c r
  | cons a p ih => simp [kb_cons_cons, ih]

#print axioms Describability.kb_append

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem kb_append_append (p s t : List ℕ) : kb (p ++ s) (p ++ t) = kb s t := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [kb_cons_cons, ih]

#print axioms Describability.kb_append_append

/-! ## An infinite branch from a descending sequence -/

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem eventually_const_of_antitone (g : ℕ → ℕ) (hg : ∀ n, g (n + 1) ≤ g n) :
    ∃ M, ∀ n ≥ M, g n = g M := by
  classical
  have hex : ∃ a, ∃ n, g n = a := ⟨g 0, 0, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  refine ⟨M, fun n hn => ?_⟩
  have hanti : Antitone g := antitone_nat_of_succ_le hg
  have h1 : g n ≤ g M := hanti hn
  have h2 : Nat.find hex ≤ g n := Nat.find_min' hex ⟨n, rfl⟩
  omega

#print axioms Describability.eventually_const_of_antitone

-- Auxiliary lemma for Corollary 15 (Kleene–Brouwer ordering); no separate counterpart in the paper (formalization tool).
/-- If σ₀ >_KB σ₁ >_KB …, then there is a z ∈ ℕ^ℕ each initial segment of which is an initial
segment of some σₙ (the key step of the well-foundedness of the Kleene–Brouwer ordering). -/
theorem path_of_descending (f : ℕ → List ℕ) (hf : ∀ n, kb (f (n + 1)) (f n) = true) :
    ∃ z : ℕ → ℕ, ∀ j, ∃ n, prefN z j <+: f n := by
  classical
  let Good : List ℕ → Prop := fun p => ∃ N, ∀ n ≥ N, p <+: f n
  have step : ∀ p, Good p → ∃ a, Good (p ++ [a]) := by
    rintro p ⟨N, hN⟩
    have hlong : ∀ n ≥ N + 1, p.length < (f n).length := by
      intro n hn
      by_contra hle
      push Not at hle
      obtain ⟨r, hr⟩ := hN n (by omega)
      have hr0 : r = [] := by
        have := congrArg List.length hr
        simp only [List.length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      obtain ⟨r', hr'⟩ := hN (n - 1) (by omega)
      have h := hf (n - 1)
      rw [show n - 1 + 1 = n by omega, ← hr, ← hr', hr0, List.append_nil] at h
      by_cases hr'0 : r' = []
      · rw [hr'0, List.append_nil, kb_irrefl] at h
        exact Bool.noConfusion h
      · rw [kb_asymm (kb_append p hr'0)] at h
        exact Bool.noConfusion h
    have hcons : ∀ n ≥ N + 1, ∃ x s, f n = p ++ x :: s := by
      intro n hn
      obtain ⟨r, hr⟩ := hN n (by omega)
      have hl := hlong n hn
      cases r with
      | nil => rw [← hr] at hl; simp at hl
      | cons x s => exact ⟨x, s, hr.symm⟩
    let g : ℕ → ℕ := fun n => (f (N + 1 + n)).getD p.length 0
    have hgD : ∀ x s, (p ++ x :: s).getD p.length 0 = x := by
      intro x s
      simp [List.getD_eq_getElem?_getD]
    have hg : ∀ n, g (n + 1) ≤ g n := by
      intro n
      obtain ⟨x1, s1, h1⟩ := hcons (N + 1 + n) (by omega)
      obtain ⟨x2, s2, h2⟩ := hcons (N + 1 + (n + 1)) (by omega)
      have hk := hf (N + 1 + n)
      rw [show N + 1 + n + 1 = N + 1 + (n + 1) by omega, h1, h2, kb_append_append,
        kb_cons_cons] at hk
      simp only [g, h1, h2, hgD]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hk
      omega
    obtain ⟨M, hM⟩ := eventually_const_of_antitone g hg
    refine ⟨g M, N + 1 + M, fun n hn => ?_⟩
    obtain ⟨x, s, hxs⟩ := hcons n (by omega)
    have hx : x = g M := by
      have := hM (n - (N + 1)) (by omega)
      simp only [g, show N + 1 + (n - (N + 1)) = n by omega, hxs, hgD] at this
      exact this
    exact ⟨s, by rw [hxs, hx]; simp⟩
  choose a ha using step
  let P : ℕ → {p : List ℕ // Good p} := fun j =>
    Nat.rec ⟨[], 0, fun n _ => List.nil_prefix⟩ (fun _ q => ⟨q.1 ++ [a q.1 q.2], ha q.1 q.2⟩) j
  let z : ℕ → ℕ := fun j => a (P j).1 (P j).2
  have hP : ∀ j, prefN z j = (P j).1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [prefN_succ, ih]
  refine ⟨z, fun j => ?_⟩
  obtain ⟨N, hN⟩ := (P j).2
  exact ⟨N, by rw [hP]; exact hN N le_rfl⟩

#print axioms Describability.path_of_descending

/-- The word coded by numbers. -/
def ofL (a : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) a

-- Auxiliary lemma for Corollary 15 (Kleene–Brouwer ordering, a standard fact); no separate counterpart in the paper (formalization tool).
/-- The Kleene–Brouwer ordering on a tree T (closed under initial segments) is a well-ordering
exactly when T has no infinite branch. -/
theorem wf_iff_no_path (T : List ℕ → Bool) (hT : ∀ σ j, T σ = true → T (σ.take j) = true) :
    (WellFounded fun a b : ℕ => T (ofL a) = true ∧ T (ofL b) = true ∧ kb (ofL a) (ofL b) = true) ↔
      ¬ ∃ z : ℕ → ℕ, ∀ k, T (prefN z k) = true := by
  constructor
  · rintro hwf ⟨z, hz⟩
    obtain ⟨k, hk⟩ := WellFounded.not_rel_apply_succ (h := hwf)
      fun k => Encodable.encode (prefN z k)
    apply hk
    simp only [ofL, Denumerable.ofNat_encode]
    exact ⟨hz _, hz _, by rw [prefN_succ]; exact kb_append _ (by simp)⟩
  · intro hno
    by_contra hwf
    rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hwf
    obtain ⟨⟨f, hf⟩⟩ := hwf
    obtain ⟨z, hz⟩ := path_of_descending (fun n => ofL (f n)) fun n => (hf n).2.2
    apply hno
    refine ⟨z, fun j => ?_⟩
    obtain ⟨n, hn⟩ := hz j
    have e := List.prefix_iff_eq_take.1 hn
    rw [e]
    exact hT _ _ (hf n).2.1

#print axioms Describability.wf_iff_no_path

/-! ## W, the indices of computable well-orderings -/

/-- The binary relation computed by the program with code e: a ≤ₑ b if φₑ(⟨a, b⟩) = 1. -/
def relOf (e a b : ℕ) : Prop := 1 ∈ (Denumerable.ofNat Code e).eval (Nat.pair a b)

/-- Well-ordering on its field (F = {a | a ≤ a}): the relation is a reflexive linear ordering on
its field, and its strict part is well-founded. -/
def IsWellOrdering (r : ℕ → ℕ → Prop) : Prop :=
  (∀ a b, r a b → r a a ∧ r b b) ∧ (∀ a b, r a b → r b a → a = b) ∧
  (∀ a b c, r a b → r b c → r a c) ∧ (∀ a b, r a a → r b b → r a b ∨ r b a) ∧
  WellFounded fun a b => r a b ∧ a ≠ b

/-- W: the indices e for which φₑ is total, 0–1-valued, and the binary relation it computes is a
well-ordering. -/
def W : Set ℕ :=
  {e | (∀ x, ∃ v, v ≤ 1 ∧ v ∈ (Denumerable.ofNat Code e).eval x) ∧ IsWellOrdering (relOf e)}

/-- The relation of the reduction: the Kleene–Brouwer ordering on the nodes of the tree Tₙ (the
tree of witnesses for p ∈ U, where p = n.unpair is the pair coded in n). -/
def Rn (n a b : ℕ) : Bool :=
  uB n.unpair (ofL a) && uB n.unpair (ofL b) && (decide (a = b) || kb (ofL a) (ofL b))

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem ofL_inj {a b : ℕ} (h : ofL a = ofL b) : a = b := by
  rw [← Denumerable.encode_ofNat (α := List ℕ) a, ← Denumerable.encode_ofNat (α := List ℕ) b]
  exact congrArg Encodable.encode h

#print axioms Describability.ofL_inj

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem isWellOrdering_Rn (n : ℕ) :
    IsWellOrdering (fun a b => Rn n a b = true) ↔ n.unpair ∉ U := by
  have hstrict : (fun a b => Rn n a b = true ∧ a ≠ b) = fun a b : ℕ =>
      uB n.unpair (ofL a) = true ∧ uB n.unpair (ofL b) = true ∧ kb (ofL a) (ofL b) = true := by
    funext a b
    apply propext
    simp only [Rn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3 | h3⟩, hne⟩
      · exact absurd h3 hne
      · exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨⟨h1, h2⟩, Or.inr h3⟩, fun hab => ?_⟩
      subst hab
      rw [kb_irrefl] at h3
      exact Bool.noConfusion h3
  have hwf := wf_iff_no_path (uB n.unpair) fun σ j h => uB_take n.unpair σ j h
  constructor
  · rintro ⟨-, -, -, -, h⟩
    rw [hstrict] at h
    have := hwf.1 h
    simpa [U] using this
  · intro hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b h
      simp only [Rn, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1, h.1.1⟩, by simp⟩, ⟨⟨h.1.2, h.1.2⟩, by simp⟩⟩
    · intro a b h1 h2
      simp only [Rn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      rcases h1.2 with h | h
      · exact h
      · rcases h2.2 with h' | h'
        · exact h'.symm
        · rw [kb_asymm h] at h'
          exact Bool.noConfusion h'
    · intro a b c h1 h2
      simp only [Rn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      refine ⟨⟨h1.1.1, h2.1.2⟩, ?_⟩
      rcases h1.2 with rfl | h
      · exact h2.2
      · rcases h2.2 with rfl | h'
        · exact Or.inr h
        · exact Or.inr (kb_trans h h')
    · intro a b h1 h2
      simp only [Rn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
      by_cases hab : a = b
      · exact Or.inl ⟨⟨h1.1.1, h2.1.1⟩, Or.inl hab⟩
      · have hne : ofL a ≠ ofL b := fun h => hab (ofL_inj h)
        rcases kb_total hne with h | h
        · exact Or.inl ⟨⟨h1.1.1, h2.1.1⟩, Or.inr h⟩
        · exact Or.inr ⟨⟨h2.1.1, h1.1.1⟩, Or.inr h⟩
    · rw [hstrict]
      refine hwf.2 ?_
      simpa [U] using hn

#print axioms Describability.isWellOrdering_Rn

-- Auxiliary lemma for Corollary 15; no separate counterpart in the paper (formalization tool).
theorem primrec_Rn : Primrec fun x : ℕ × ℕ × ℕ => Rn x.1 x.2.1 x.2.2 := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
  have hnn : Primrec fun x : ℕ × ℕ × ℕ => x.1.unpair := Primrec.unpair.comp Primrec.fst
  have ha : Primrec fun x : ℕ × ℕ × ℕ => ofL x.2.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.snd)
  have hb : Primrec fun x : ℕ × ℕ × ℕ => ofL x.2.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.snd)
  exact hand.comp (hand.comp (primrec_uB.comp hnn ha) (primrec_uB.comp hnn hb))
    (hor.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (primrec_kb.comp ha hb))

#print axioms Describability.primrec_Rn

-- Auxiliary lemma for Corollary 15: the core of the proof of "W is not hyperarithmetic" (Kleene); the paper only cites it.
/-- The reduction Uᶜ ≤ W: there is a computable eN with n.unpair ∉ U ⇔ eN(n) ∈ W. -/
theorem exists_reduction_W_U : ∃ eN : ℕ → ℕ, Computable eN ∧ ∀ n, n.unpair ∉ U ↔ eN n ∈ W := by
  let F : ℕ → ℕ := fun x =>
    bif Rn x.unpair.1 x.unpair.2.unpair.1 x.unpair.2.unpair.2 then 1 else 0
  have hF : Computable F := by
    have h : Primrec fun x : ℕ => (x.unpair.1, x.unpair.2.unpair.1, x.unpair.2.unpair.2) :=
      Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.pair
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    exact (Primrec.cond (primrec_Rn.comp h) (Primrec.const 1) (Primrec.const 0)).to_comp
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨fun n => Encodable.encode (Code.curry c n), ?_, fun n => ?_⟩
  · exact (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp
  · have hev : ∀ x, (Denumerable.ofNat Code (Encodable.encode (Code.curry c n))).eval x =
        Part.some (F (Nat.pair n x)) := by
      intro x
      rw [Denumerable.ofNat_encode, Code.eval_curry, hc]
      rfl
    have hrel : relOf (Encodable.encode (Code.curry c n)) = fun a b => Rn n a b = true := by
      funext a b
      apply propext
      simp only [relOf, hev, Part.mem_some_iff, F, Nat.unpair_pair]
      cases Rn n a b <;> simp
    rw [← isWellOrdering_Rn n]
    simp only [W, Set.mem_ofPred_eq, hrel]
    constructor
    · intro h
      refine ⟨fun x => ⟨F (Nat.pair n x), ?_, by rw [hev]; exact Part.mem_some _⟩, h⟩
      simp only [F]
      cases Rn _ _ _ <;> simp
    · exact fun h => h.2

#print axioms Describability.exists_reduction_W_U

-- Auxiliary lemma for Corollary 15: the core of the proof of "W is not hyperarithmetic" (Kleene); the paper only cites it.
/-- The reduction Dg ≤ W: there is a computable eN with n ∈ Dg ⇔ eN(n) ∈ W. -/
theorem exists_reduction_W : ∃ eN : ℕ → ℕ, Computable eN ∧ ∀ n, n ∈ Dg ↔ eN n ∈ W := by
  obtain ⟨eN, hc, h⟩ := exists_reduction_W_U
  refine ⟨fun n => eN (Nat.pair n n), hc.comp (Primrec₂.natPair.comp Primrec.id Primrec.id).to_comp,
    fun n => ?_⟩
  rw [← h, Nat.unpair_pair]
  rfl

#print axioms Describability.exists_reduction_W

/-! ## Corollary 15 -/

/-- In the paper: Corollary 15: "W is not hyperarithmetic". Here more strongly: W is not even Σ¹₁. -/
theorem not_sigma11_W : ¬ Sigma11 W := by
  intro h
  obtain ⟨eN, heN, hred⟩ := exists_reduction_W
  apply not_sigma11_Dg
  have := sigma11_preimage eN heN h
  convert this using 1
  ext n
  exact hred n

#print axioms Describability.not_sigma11_W

-- In the paper: Corollary 15: "W is not hyperarithmetic", stated as Δ¹₁ (see the file header on the deviation).
/-- W is not Δ¹₁ (by Kleene's theorem: not hyperarithmetic). -/
theorem not_delta11_W : ¬ Delta11 W := fun h => not_sigma11_W h.1

#print axioms Describability.not_delta11_W

open Classical in
/-- The ability "recognizes which computable orderings are well-orderings": χ_W. -/
noncomputable def chiW (n : ℕ) : ℕ := if n ∈ W then 1 else 0

-- In the paper: Corollary 15: the characteristic function of W (the "ability") is not hyperarithmetic.
/-- χ_W is not hyperarithmetic. -/
theorem chiW_not_hyperarithmetic : ¬ Hyperarithmetic chiW := by
  intro h
  apply not_sigma11_W
  have := sigma11_preimage (fun n : ℕ => (n, 1))
    (Computable.pair Computable.id (Computable.const 1)) h.1
  convert this using 1
  ext n
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, chiW]
  split_ifs with hn <;> simp [hn]

#print axioms Describability.chiW_not_hyperarithmetic

/-- In the paper: Corollary 15 (for W): the ability of the agent to recognize which computable
orderings are well-orderings has no Σ¹₁, effectively surely refutable or effectively
verifiable-in-the-limit version in any certification format. -/
theorem cor15 {α : Type*} [Primcodable α] :
    ¬ ∃ (Φ : List α → ℕ → Option ℕ) (H : Set (ℕ → α)), CertFormat chiW Φ H ∧
      (Sigma11Cl H ∨ EffSurelyRefutableN H ∨ EffLimitVerifiableN H) := by
  rintro ⟨Φ, H, hF, hH | hH⟩
  · exact thm14b chiW_not_hyperarithmetic ⟨Φ, H, hF, hH⟩
  · exact thm14b_special chiW_not_hyperarithmetic ⟨Φ, H, hF, hH⟩

#print axioms Describability.cor15

end Describability
