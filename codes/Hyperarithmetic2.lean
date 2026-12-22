import Describability.Hyperarithmetic1

/-!
# The hyperarithmetic hierarchy, part 2: HYP ⊆ Δ¹₁

In the paper: "hyperarithmetic" (Theorem 14(b), Corollary 15). Here is the easier direction of
the Suslin–Kleene theorem: every H(a) (a ∈ O) is Δ¹₁ (`hyperarithmetic_Hs`), and the Δ¹₁
functions are closed under relative computability (`hyperarithmetic_of_recIn`); hence if
f ≤_T H(a), then the graph of f is Δ¹₁ (`hyperarithmetic_of_HYP`).

**Proof.** For fixed a ∈ O, a pair of functions (F, P) (coded in h: F(u, i) = h(2⟨u,i⟩),
P(u, v) = h(2⟨u,v⟩+1)) is *good* if for every notation u ∈ {a} ∪ {v | P(a, v) = 1} it satisfies
one step of the H-recursion and of the <_O-predecessor relation (`cond`, an arithmetical
condition in h). By induction along O, for a good pair F(a, ·) = H(a) and
P(a, ·) = {v | v <_O a}; the true pair is good. Hence H(a)(i) = m ⇔ ∃ good h, F(a, i) = m, and
H(a)(i) ≠ m ⇔ ∃ good h, F(a, i) ≠ m: both are Σ¹₁.
-/

namespace Describability.Hyper

open Nat.Partrec (Code)
open Describability.Normal

/-! ## Δ-statements (S11 and its negation is also S11) -/

/-- Both P and ¬P are Σ¹₁ (in the sense of `S11`). -/
def Dl {γ : Type*} [Primcodable γ] (P : γ → (ℕ → ℕ) → Prop) : Prop :=
  S11 P ∧ S11 fun c h => ¬ P c h

section Dl

variable {γ γ' : Type*} [Primcodable γ] [Primcodable γ']

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.of_iff {P P' : γ → (ℕ → ℕ) → Prop} (hP : Dl P) (he : ∀ c h, P c h ↔ P' c h) :
    Dl P' :=
  ⟨hP.1.of_iff he, hP.2.of_iff fun c h => by rw [he]⟩

#print axioms Describability.Hyper.Dl.of_iff

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.not {P : γ → (ℕ → ℕ) → Prop} (hP : Dl P) : Dl fun c h => ¬ P c h :=
  ⟨hP.2, hP.1.of_iff fun c h => by simp⟩

#print axioms Describability.Hyper.Dl.not

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.and {P Q : γ → (ℕ → ℕ) → Prop} (hP : Dl P) (hQ : Dl Q) :
    Dl fun c h => P c h ∧ Q c h :=
  ⟨hP.1.and hQ.1, (hP.2.or hQ.2).of_iff fun c h => by tauto⟩

#print axioms Describability.Hyper.Dl.and

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.or {P Q : γ → (ℕ → ℕ) → Prop} (hP : Dl P) (hQ : Dl Q) :
    Dl fun c h => P c h ∨ Q c h :=
  ⟨hP.1.or hQ.1, (hP.2.and hQ.2).of_iff fun c h => by tauto⟩

#print axioms Describability.Hyper.Dl.or

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.imp {P Q : γ → (ℕ → ℕ) → Prop} (hP : Dl P) (hQ : Dl Q) :
    Dl fun c h => P c h → Q c h :=
  (hP.not.or hQ).of_iff fun c h => by tauto

#print axioms Describability.Hyper.Dl.imp

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.iff {P Q : γ → (ℕ → ℕ) → Prop} (hP : Dl P) (hQ : Dl Q) :
    Dl fun c h => (P c h ↔ Q c h) :=
  ((hP.imp hQ).and (hQ.imp hP)).of_iff fun c h => by tauto

#print axioms Describability.Hyper.Dl.iff

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.forall {Q : γ × ℕ → (ℕ → ℕ) → Prop} (hQ : Dl Q) : Dl fun c h => ∀ m, Q (c, m) h :=
  ⟨hQ.1.forall, hQ.2.exists.of_iff fun c h => by simp⟩

#print axioms Describability.Hyper.Dl.forall

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.exists {Q : γ × ℕ → (ℕ → ℕ) → Prop} (hQ : Dl Q) : Dl fun c h => ∃ m, Q (c, m) h :=
  ⟨hQ.1.exists, hQ.2.forall.of_iff fun c h => by simp⟩

#print axioms Describability.Hyper.Dl.exists

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.comp {P : γ → (ℕ → ℕ) → Prop} (hP : Dl P) {f : γ' → γ} (hf : Computable f) :
    Dl fun c h => P (f c) h :=
  ⟨hP.1.comp hf, hP.2.comp hf⟩

#print axioms Describability.Hyper.Dl.comp

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Op.not_S11 {R : γ → (ℕ → ℕ) → Prop} (hR : Op R) : S11 fun c h => ¬ R c h := by
  obtain ⟨ℓ, D, hℓ, hD, hs⟩ := hR
  have hE : Computable₂ fun (p : γ × ℕ) (σ : List ℕ) => !D p.1 p.2 σ :=
    Primrec.not.to_comp.comp (hD.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))
  refine (S11.of_pi (Op.atom hE (p := fun q => ℓ q.1 q.2) (hℓ.comp Computable.fst
    Computable.snd))).of_iff fun c h => ?_
  rw [hs]
  simp

#print axioms Describability.Hyper.Op.not_S11

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Dl.of_op {R : γ → (ℕ → ℕ) → Prop} (hR : Op R) : Dl R :=
  ⟨S11.of_op hR, Op.not_S11 hR⟩

#print axioms Describability.Hyper.Dl.of_op

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- A decidable condition on two values of h. -/
theorem dl_atom2 {R : γ → ℕ → ℕ → Bool}
    (hR : Computable fun p : γ × ℕ × ℕ => R p.1 p.2.1 p.2.2) {p₁ p₂ : γ → ℕ}
    (h₁ : Computable p₁) (h₂ : Computable p₂) :
    Dl fun c h => R c (h (p₁ c)) (h (p₂ c)) = true := by
  have hE : Computable₂ fun (c : γ) (σ : List ℕ) => R c (σ.getD (p₁ c) 0) (σ.getD (p₂ c) 0) :=
    hR.comp (Computable.pair Computable.fst (Computable.pair
      ((Primrec.list_getD 0).to_comp.comp Computable.snd (h₁.comp Computable.fst))
      ((Primrec.list_getD 0).to_comp.comp Computable.snd (h₂.comp Computable.fst))))
  have hp : Computable fun c : γ => max (p₁ c) (p₂ c) + 1 :=
    Primrec.succ.to_comp.comp (Primrec.nat_max.to_comp.comp h₁ h₂)
  have key : ∀ c h, R c (h (p₁ c)) (h (p₂ c)) =
      R c ((prefN h (max (p₁ c) (p₂ c) + 1)).getD (p₁ c) 0)
        ((prefN h (max (p₁ c) (p₂ c) + 1)).getD (p₂ c) 0) := fun c h => by
    rw [getD_prefN h (by omega), getD_prefN h (by omega)]
  refine ⟨S11.of_op ((Op.atom hE hp).of_iff fun c h => by rw [← key]), ?_⟩
  have hE' : Computable₂ fun (c : γ) (σ : List ℕ) =>
      !R c (σ.getD (p₁ c) 0) (σ.getD (p₂ c) 0) := Primrec.not.to_comp.comp hE
  exact S11.of_op ((Op.atom hE' hp).of_iff fun c h => by rw [← key]; simp)

#print axioms Describability.Hyper.dl_atom2

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem dl_atom {R : γ → ℕ → Bool} (hR : Computable₂ R) {p : γ → ℕ} (hp : Computable p) :
    Dl fun c h => R c (h (p c)) = true :=
  (dl_atom2 (R := fun c a _ => R c a) (hR.comp Computable.fst (Computable.fst.comp Computable.snd))
    hp hp).of_iff fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_atom

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem dl_const {q : γ → Bool} (hq : Computable q) : Dl fun c (_ : ℕ → ℕ) => q c = true :=
  (dl_atom (R := fun c _ => q c) (hq.comp Computable.fst) (Computable.const 0)).of_iff
    fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_const

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem dl_prop {p : γ → Prop} [DecidablePred p] (hp : Computable fun c => decide (p c)) :
    Dl fun c (_ : ℕ → ℕ) => p c :=
  (dl_const hp).of_iff fun _ _ => decide_eq_true_iff

#print axioms Describability.Hyper.dl_prop

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- "m ∈ φₑ(n)" is Σ⁰₁, hence Δ. -/
theorem dl_eval {e n m : γ → ℕ} (he : Computable e) (hn : Computable n) (hm : Computable m) :
    Dl fun c (_ : ℕ → ℕ) => m c ∈ (Denumerable.ofNat Code (e c)).eval (n c) := by
  refine Dl.of_op ⟨fun _ _ => 0, fun c s _ => decide (Code.evaln s (Denumerable.ofNat Code (e c))
    (n c) = some (m c)), Computable.const 0, ?_, fun c h => ?_⟩
  · have hev : Computable fun p : γ × ℕ × List ℕ =>
        Code.evaln p.2.1 (Denumerable.ofNat Code (e p.1)) (n p.1) :=
      Code.primrec_evaln.to_comp.comp (Computable.pair (Computable.pair
        (Computable.fst.comp Computable.snd)
        ((Primrec.ofNat Code).to_comp.comp (he.comp Computable.fst))) (hn.comp Computable.fst))
    exact Primrec.eq.decide.to_comp.comp hev (Primrec.option_some.to_comp.comp
      (hm.comp Computable.fst))
  · simp only [decide_eq_true_eq]
    constructor
    · intro hin
      obtain ⟨s, hs⟩ := Code.evaln_complete.1 hin
      exact ⟨s, Option.mem_def.1 hs⟩
    · rintro ⟨s, hs⟩
      exact Code.evaln_sound (Option.mem_def.2 hs)

#print axioms Describability.Hyper.dl_eval

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- Membership in the jump set (of a slice h of the oracle) is Σ⁰₁, hence Δ. -/
theorem dl_jump {pw pi : γ → ℕ} (hpw : Primrec pw) (hpi : Computable pi) :
    Dl fun c h => pi c ∈ JumpSet (fun j => h (2 * Nat.pair (pw c) j)) := by
  have hbase : Op fun c h => ∃ L s, Code.evaln s (Denumerable.ofNat Code (pi c).unpair.1)
      (Nat.pair (pi c).unpair.2 (Encodable.encode (prefN h L))) = some 1 := by
    refine ⟨fun _ t => t.unpair.1, fun c t σ => decide (Code.evaln t.unpair.2
      (Denumerable.ofNat Code (pi c).unpair.1) (Nat.pair (pi c).unpair.2
        (Encodable.encode σ)) = some 1), (Computable.fst.comp (Computable.unpair.comp
          Computable.snd)), ?_, fun c h => ?_⟩
    · have hp : Computable fun p : γ × ℕ × List ℕ => (pi p.1).unpair :=
        Computable.unpair.comp (hpi.comp Computable.fst)
      have hev : Computable fun p : γ × ℕ × List ℕ => Code.evaln p.2.1.unpair.2
          (Denumerable.ofNat Code (pi p.1).unpair.1) (Nat.pair (pi p.1).unpair.2
            (Encodable.encode p.2.2)) :=
        Code.primrec_evaln.to_comp.comp (Computable.pair (Computable.pair
          (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.snd)))
          ((Primrec.ofNat Code).to_comp.comp (Computable.fst.comp hp)))
          (Primrec₂.natPair.to_comp.comp (Computable.snd.comp hp)
            (Computable.encode.comp (Computable.snd.comp Computable.snd))))
      exact Primrec.eq.decide.to_comp.comp hev (Computable.const _)
    · simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨L, s, hs⟩; exact ⟨Nat.pair L s, by simpa using hs⟩
      · rintro ⟨t, ht⟩; exact ⟨_, _, ht⟩
  have h2 := hbase.reindex (r := fun c j => 2 * Nat.pair (pw c) j)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp (hpw.comp Primrec.fst)
      Primrec.snd))
  exact (Dl.of_op h2).of_iff fun c h => Iff.rfl

#print axioms Describability.Hyper.dl_jump

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- Function quantifier: S11 P ⇒ {c | ∃h P c h} is Σ¹₁ (in Kleene normal form). -/
theorem sigma11_exists_fun {P : γ → (ℕ → ℕ) → Prop} (hP : S11 P) :
    Sigma11 {c | ∃ h, P c h} := by
  have h1 := (hP.reindex (r := fun _ i => Nat.pair 0 i)
    (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd)).existsF
  convert h1.sigma11_zero using 1
  ext c
  simp only [Set.mem_ofPred_eq]
  have e : ∀ f : ℕ → ℕ, (fun i => fcons f (fun _ => 0) (Nat.pair 0 i)) = f := fun f => by
    funext i; simp [fcons]
  simp only [e]

#print axioms Describability.Hyper.sigma11_exists_fun

end Dl

/-! ## The good (F, P) pairs -/

/-- The position of F(u, i) in h. -/
def posF (u i : ℕ) : ℕ := 2 * Nat.pair u i
/-- The position of P(u, v) in h. -/
def posP (u v : ℕ) : ℕ := 2 * Nat.pair u v + 1

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_posF : Primrec₂ posF :=
  Primrec.nat_mul.comp (Primrec.const 2) Primrec₂.natPair

#print axioms Describability.Hyper.primrec_posF

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem primrec_posP : Primrec₂ posP :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec₂.natPair)

#print axioms Describability.Hyper.primrec_posP

/-- One step of the H-recursion and of the predecessor relation at notation u (for the pair
F, P coded in h). -/
def cond (h : ℕ → ℕ) (u : ℕ) : Prop :=
  (u = 1 → (∀ i, h (posF u i) = 0) ∧ ∀ v, h (posP u v) ≠ 1) ∧
  (∀ w, u = 2 ^ w → w ≠ 0 →
    (∀ i, (i ∈ JumpSet (fun j => h (2 * Nat.pair w j)) ∧ h (posF u i) = 1) ∨
      (i ∉ JumpSet (fun j => h (2 * Nat.pair w j)) ∧ h (posF u i) = 0)) ∧
    ∀ v, (h (posP u v) = 1 ↔ (v = w ∨ h (posP w v) = 1))) ∧
  (∀ e, u = 3 * 5 ^ e →
    (∀ v, (h (posP u v) = 1 ↔ ∃ n m, m ∈ (Denumerable.ofNat Code e).eval n ∧
      (v = m ∨ h (posP m v) = 1))) ∧
    ∀ k, (h (posP u k.unpair.1) = 1 ∧ h (posF u k) = h (posF k.unpair.1 k.unpair.2)) ∨
      (h (posP u k.unpair.1) ≠ 1 ∧ h (posF u k) = 0))

/-- A good pair at notation x: the step holds at x and at every element of P(x, ·). -/
def Good (h : ℕ → ℕ) (x : ℕ) : Prop := cond h x ∧ ∀ u, h (posP x u) = 1 → cond h u

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- From a good pair the true H and <_O can be read off (induction along O). -/
theorem good_spec {o : Option ℕ} {x : ℕ} (hx : OK o x) : o = none → ∀ h, Good h x →
    (∀ i, h (posF x i) = Hs x i) ∧ (∀ v, h (posP x v) = 1 ↔ ltO v x) ∧
      ∀ v, ltO v x → ∀ i, h (posF v i) = Hs v i := by
  induction hx with
  | one =>
    intro _ h hg
    obtain ⟨h1, h2⟩ := hg.1.1 rfl
    refine ⟨fun i => by rw [h1, Hs_one], fun v => ⟨fun hv => absurd hv (h2 v),
      fun hv => absurd hv (not_ltO_one v)⟩, fun v hv => absurd hv (not_ltO_one v)⟩
  | @succ a ha iha =>
    intro _ h hg
    have ha0 : a ≠ 0 := OK_ne_zero ha
    obtain ⟨hF, hP⟩ := hg.1.2.1 a rfl ha0
    have hga : Good h a := by
      refine ⟨hg.2 a ((hP a).2 (Or.inl rfl)), fun u hu => hg.2 u ((hP u).2 (Or.inr hu))⟩
    obtain ⟨ia1, ia2, ia3⟩ := iha rfl h hga
    have eF : (fun j => h (2 * Nat.pair a j)) = Hs a := funext ia1
    refine ⟨fun i => ?_, fun v => ?_, fun v hv => ?_⟩
    · rw [Hs_two_pow ha]
      simp only [Jf]
      rcases hF i with ⟨hi, hv⟩ | ⟨hi, hv⟩
      · rw [eF] at hi; rw [hv, if_pos hi]
      · rw [eF] at hi; rw [hv, if_neg hi]
    · rw [hP v, ia2 v, ltO_two_pow_iff ha]
    · rcases (ltO_two_pow_iff ha).1 hv with rfl | hv'
      · exact ia1
      · exact ia3 v hv'
  | succLt => intro h; cases h
  | succLtTrans => intro h; cases h
  | @lim e f hf hO hlt ihO _ =>
    intro _ h hg
    obtain ⟨hP, hF⟩ := hg.1.2.2 e rfl
    have hgn : ∀ n, Good h (f n) := fun n =>
      ⟨hg.2 _ ((hP _).2 ⟨n, f n, hf n, Or.inl rfl⟩),
        fun u hu => hg.2 u ((hP u).2 ⟨n, f n, hf n, Or.inr hu⟩)⟩
    have IH := fun n => ihO n rfl h (hgn n)
    have hPx : ∀ v, h (posP (3 * 5 ^ e) v) = 1 ↔ ltO v (3 * 5 ^ e) := by
      intro v
      rw [hP v, ltO_lim_iff hf hO hlt]
      constructor
      · rintro ⟨n, m, hm, hv⟩
        have : m = f n := Part.mem_unique hm (hf n)
        subst this
        rcases hv with rfl | hv
        · exact ⟨n, Or.inl rfl⟩
        · exact ⟨n, Or.inr ((IH n).2.1 v |>.1 hv)⟩
      · rintro ⟨n, hv⟩
        refine ⟨n, f n, hf n, ?_⟩
        rcases hv with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr ((IH n).2.1 v |>.2 hv)
    have hbelow : ∀ v, ltO v (3 * 5 ^ e) → ∀ i, h (posF v i) = Hs v i := by
      intro v hv
      obtain ⟨n, rfl | hv'⟩ := (ltO_lim_iff hf hO hlt).1 hv
      · exact (IH n).1
      · exact (IH n).2.2 v hv'
    refine ⟨fun k => ?_, hPx, hbelow⟩
    rw [Hs_lim]
    rcases hF k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl := (hPx _).1 h1
      rw [if_pos hl, h2, hbelow _ hl]
    · have hl : ¬ ltO k.unpair.1 (3 * 5 ^ e) := fun hl => h1 ((hPx _).2 hl)
      rw [if_neg hl, h2]
  | limLt => intro h; cases h
  | limLtTrans => intro h; cases h

#print axioms Describability.Hyper.good_spec

open Classical in
/-- The true pair: F = H, P = <_O. -/
noncomputable def hStar (p : ℕ) : ℕ :=
  if p % 2 = 0 then Hs (p / 2).unpair.1 (p / 2).unpair.2
  else if ltO (p / 2).unpair.2 (p / 2).unpair.1 then 1 else 0

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem hStar_posF (u i : ℕ) : hStar (posF u i) = Hs u i := by
  simp [hStar, posF]

#print axioms Describability.Hyper.hStar_posF

open Classical in
-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem hStar_posP (u v : ℕ) : hStar (posP u v) = if ltO v u then 1 else 0 := by
  have h1 : (2 * Nat.pair u v + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * Nat.pair u v + 1) / 2 = Nat.pair u v := by omega
  simp only [hStar, posP, h1, h2, if_false, Nat.unpair_pair]

#print axioms Describability.Hyper.hStar_posP

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem hStar_posP_eq_one (u v : ℕ) : hStar (posP u v) = 1 ↔ ltO v u := by
  rw [hStar_posP]; split_ifs with h <;> simp [h]

#print axioms Describability.Hyper.hStar_posP_eq_one

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem cond_hStar {u : ℕ} (hu : OK none u) : cond hStar u := by
  have eF : ∀ w, (fun j => hStar (2 * Nat.pair w j)) = Hs w := fun w =>
    funext fun j => hStar_posF w j
  refine ⟨fun h1 => ?_, fun w hw hw0 => ?_, fun e he => ?_⟩
  · subst h1
    refine ⟨fun i => by rw [hStar_posF, Hs_one], fun v hv => ?_⟩
    exact not_ltO_one v ((hStar_posP_eq_one 1 v).1 hv)
  · subst hw
    have hwO := mem_O_two_pow hw0 hu
    refine ⟨fun i => ?_, fun v => ?_⟩
    · rw [eF, hStar_posF, Hs_two_pow hwO]
      simp only [Jf]
      by_cases hi : i ∈ JumpSet (Hs w)
      · exact Or.inl ⟨hi, if_pos hi⟩
      · exact Or.inr ⟨hi, if_neg hi⟩
    · rw [hStar_posP_eq_one, hStar_posP_eq_one, ltO_two_pow_iff hwO]
  · subst he
    obtain ⟨f, hf, hO, hlt⟩ := mem_O_lim hu
    refine ⟨fun v => ?_, fun k => ?_⟩
    · rw [hStar_posP_eq_one, ltO_lim_iff hf hO hlt]
      constructor
      · rintro ⟨n, hv⟩
        refine ⟨n, f n, hf n, ?_⟩
        rcases hv with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr ((hStar_posP_eq_one _ _).2 hv)
      · rintro ⟨n, m, hm, hv⟩
        have : m = f n := Part.mem_unique hm (hf n)
        subst this
        rcases hv with rfl | hv
        · exact ⟨n, Or.inl rfl⟩
        · exact ⟨n, Or.inr ((hStar_posP_eq_one _ _).1 hv)⟩
    · rw [hStar_posF, hStar_posF, Hs_lim, hStar_posP_eq_one]
      by_cases hk : ltO k.unpair.1 (3 * 5 ^ e)
      · exact Or.inl ⟨hk, if_pos hk⟩
      · exact Or.inr ⟨fun h => hk ((hStar_posP_eq_one _ _).1 h), if_neg hk⟩

#print axioms Describability.Hyper.cond_hStar

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem good_hStar {a : ℕ} (ha : OK none a) : Good hStar a :=
  ⟨cond_hStar ha, fun u hu => cond_hStar (ltO_mem ((hStar_posP_eq_one _ _).1 hu)).1⟩

#print axioms Describability.Hyper.good_hStar

/-! ## Goodness is an arithmetical (Δ) condition -/

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem dl_cond : Dl fun (u : ℕ) h => cond h u := by
  have hpow2 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hval : ∀ {γ : Type} [Primcodable γ] {p : γ → ℕ} (_ : Computable p) (v : ℕ),
      Dl fun c h => h (p c) = v := fun {γ} _ {p} hp v =>
    (dl_atom (R := fun _ a => decide (a = v)) (Primrec.eq.decide.to_comp.comp
      Computable.snd (Computable.const v)) hp).of_iff fun _ _ => by simp
  -- branch 1: u = 1
  have b1 : Dl fun (u : ℕ) h => u = 1 → (∀ i, h (posF u i) = 0) ∧ ∀ v, h (posP u v) ≠ 1 := by
    refine Dl.imp ((dl_const (q := fun u : ℕ => decide (u = 1))
      (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 1))).of_iff
        fun _ _ => by simp) (Dl.and ?_ ?_)
    · exact Dl.forall (hval (primrec_posF.to_comp.comp Computable.fst Computable.snd) 0)
    · exact Dl.forall (hval (primrec_posP.to_comp.comp Computable.fst Computable.snd) 1).not
  -- branch 2: u = 2^w
  have b2 : Dl fun (u : ℕ) h => ∀ w, u = 2 ^ w → w ≠ 0 →
      (∀ i, (i ∈ JumpSet (fun j => h (2 * Nat.pair w j)) ∧ h (posF u i) = 1) ∨
        (i ∉ JumpSet (fun j => h (2 * Nat.pair w j)) ∧ h (posF u i) = 0)) ∧
      ∀ v, (h (posP u v) = 1 ↔ (v = w ∨ h (posP w v) = 1)) := by
    -- p = ((u, w), i)
    have hJ := dl_jump (γ := (ℕ × ℕ) × ℕ) (pw := fun p => p.1.2) (pi := fun p => p.2)
      (Primrec.snd.comp Primrec.fst) Computable.snd
    have hF : ∀ v : ℕ, Dl fun (p : (ℕ × ℕ) × ℕ) h => h (posF p.1.1 p.2) = v := fun v =>
      hval (primrec_posF.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd) v
    have hA : Dl fun (p : ℕ × ℕ) h => ∀ i,
        (i ∈ JumpSet (fun j => h (2 * Nat.pair p.2 j)) ∧ h (posF p.1 i) = 1) ∨
        (i ∉ JumpSet (fun j => h (2 * Nat.pair p.2 j)) ∧ h (posF p.1 i) = 0) :=
      Dl.forall (Dl.or (hJ.and (hF 1)) (hJ.not.and (hF 0)))
    have hl : Dl fun (p : (ℕ × ℕ) × ℕ) h => h (posP p.1.1 p.2) = 1 :=
      hval (primrec_posP.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd) 1
    have hr : Dl fun (p : (ℕ × ℕ) × ℕ) h => p.2 = p.1.2 ∨ h (posP p.1.2 p.2) = 1 :=
      Dl.or (dl_prop (p := fun p : (ℕ × ℕ) × ℕ => p.2 = p.1.2)
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.snd.comp
          Computable.fst)))
        (hval (primrec_posP.to_comp.comp (Computable.snd.comp Computable.fst)
          Computable.snd) 1)
    have hB : Dl fun (p : ℕ × ℕ) h => ∀ v, (h (posP p.1 v) = 1 ↔ (v = p.2 ∨ h (posP p.2 v) = 1)) :=
      Dl.forall (hl.iff hr)
    have h1 : Dl fun (p : ℕ × ℕ) (_ : ℕ → ℕ) => p.1 = 2 ^ p.2 :=
      dl_prop (p := fun p : ℕ × ℕ => p.1 = 2 ^ p.2)
        (Primrec.eq.decide.to_comp.comp Computable.fst (hpow2.to_comp.comp (Computable.const 2)
          Computable.snd))
    have h2 : Dl fun (p : ℕ × ℕ) (_ : ℕ → ℕ) => p.2 ≠ 0 :=
      (dl_prop (p := fun p : ℕ × ℕ => p.2 = 0)
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))).not
    exact (Dl.forall (h1.imp (h2.imp (hA.and hB)))).of_iff fun _ _ => Iff.rfl
  -- branch 3: u = 3·5^e
  have b3 : Dl fun (u : ℕ) h => ∀ e, u = 3 * 5 ^ e →
      (∀ v, (h (posP u v) = 1 ↔ ∃ n m, m ∈ (Denumerable.ofNat Code e).eval n ∧
        (v = m ∨ h (posP m v) = 1))) ∧
      ∀ k, (h (posP u k.unpair.1) = 1 ∧ h (posF u k) = h (posF k.unpair.1 k.unpair.2)) ∨
        (h (posP u k.unpair.1) ≠ 1 ∧ h (posF u k) = 0) := by
    -- p = ((u, e), v); inside: (((p, n), m)
    have hl : Dl fun (p : (ℕ × ℕ) × ℕ) h => h (posP p.1.1 p.2) = 1 :=
      hval (primrec_posP.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd) 1
    have hin : Dl fun (q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) h =>
        q.2 ∈ (Denumerable.ofNat Code q.1.1.1.2).eval q.1.2 ∧
          (q.1.1.2 = q.2 ∨ h (posP q.2 q.1.1.2) = 1) :=
      (dl_eval (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
        Computable.fst))) (Computable.snd.comp Computable.fst) Computable.snd).and
        (Dl.or (dl_prop (p := fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 = q.2)
          (Primrec.eq.decide.to_comp.comp (Computable.snd.comp (Computable.fst.comp
            Computable.fst)) Computable.snd))
          (hval (primrec_posP.to_comp.comp Computable.snd (Computable.snd.comp
            (Computable.fst.comp Computable.fst))) 1))
    have hA : Dl fun (p : ℕ × ℕ) h => ∀ v, (h (posP p.1 v) = 1 ↔ ∃ n m,
        m ∈ (Denumerable.ofNat Code p.2).eval n ∧ (v = m ∨ h (posP m v) = 1)) :=
      Dl.forall (hl.iff (Dl.exists (Dl.exists hin)))
    -- p = ((u, e), k)
    have hP1 : Dl fun (p : (ℕ × ℕ) × ℕ) h => h (posP p.1.1 p.2.unpair.1) = 1 :=
      hval (primrec_posP.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))) 1
    have hFF : Dl fun (p : (ℕ × ℕ) × ℕ) h =>
        h (posF p.1.1 p.2) = h (posF p.2.unpair.1 p.2.unpair.2) :=
      (dl_atom2 (R := fun _ a b => decide (a = b)) (Primrec.eq.decide.to_comp.comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (primrec_posF.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (primrec_posF.to_comp.comp (Computable.fst.comp (Computable.unpair.comp
          Computable.snd)) (Computable.snd.comp (Computable.unpair.comp
            Computable.snd)))).of_iff fun _ _ => by simp
    have hF0 : Dl fun (p : (ℕ × ℕ) × ℕ) h => h (posF p.1.1 p.2) = 0 :=
      hval (primrec_posF.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd) 0
    have hB : Dl fun (p : ℕ × ℕ) h => ∀ k,
        (h (posP p.1 k.unpair.1) = 1 ∧ h (posF p.1 k) = h (posF k.unpair.1 k.unpair.2)) ∨
        (h (posP p.1 k.unpair.1) ≠ 1 ∧ h (posF p.1 k) = 0) :=
      Dl.forall (Dl.or (hP1.and hFF) (hP1.not.and hF0))
    have h1 : Dl fun (p : ℕ × ℕ) (_ : ℕ → ℕ) => p.1 = 3 * 5 ^ p.2 :=
      dl_prop (p := fun p : ℕ × ℕ => p.1 = 3 * 5 ^ p.2)
        (Primrec.eq.decide.to_comp.comp Computable.fst (Primrec.nat_mul.to_comp.comp
          (Computable.const 3) (hpow2.to_comp.comp (Computable.const 5) Computable.snd)))
    exact (Dl.forall (h1.imp (hA.and hB))).of_iff fun _ _ => Iff.rfl
  exact (b1.and (b2.and b3)).of_iff fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_cond

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem dl_good : Dl fun (x : ℕ) h => Good h x := by
  have hval : Dl fun (p : ℕ × ℕ) h => h (posP p.1 p.2) = 1 :=
    (dl_atom (R := fun _ a => decide (a = 1)) (Primrec.eq.decide.to_comp.comp
      Computable.snd (Computable.const 1)) (primrec_posP.to_comp.comp Computable.fst
        Computable.snd)).of_iff fun _ _ => by simp
  exact (dl_cond.and (Dl.forall (hval.imp (dl_cond.comp Computable.snd)))).of_iff
    fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_good

/-! ## H(a) is Δ¹₁ -/

/-- One half of the Suslin–Kleene theorem, first step: every H(a) (a ∈ O) is hyperarithmetic in
the formalized sense (its graph is Δ¹₁). -/
theorem hyperarithmetic_Hs {a : ℕ} (ha : OK none a) : Hyperarithmetic (Hs a) := by
  have hval : ∀ (b : Bool), Dl fun (p : ℕ × ℕ) h => decide (h (posF a p.1) = p.2) = b :=
    fun b => (dl_atom (R := fun p v => decide (decide (v = p.2) = b))
      (Primrec.eq.decide.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.snd
        (Computable.snd.comp Computable.fst)) (Computable.const b))
      (primrec_posF.to_comp.comp (Computable.const a) Computable.fst)).of_iff
        fun _ _ => by simp
  have hgood : Dl fun (_ : ℕ × ℕ) h => Good h a :=
    dl_good.comp (Computable.const a)
  refine ⟨?_, ?_⟩
  · convert sigma11_exists_fun (hgood.and (hval true)).1 using 1
    ext p
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    constructor
    · intro hp
      exact ⟨hStar, good_hStar ha, by rw [hStar_posF]; exact hp⟩
    · rintro ⟨h, hg, hp⟩
      rw [← hp, (good_spec ha rfl h hg).1]
  · convert sigma11_exists_fun (hgood.and (hval false)).1 using 1
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, decide_eq_false_iff_not]
    constructor
    · intro hp
      exact ⟨hStar, good_hStar ha, by rw [hStar_posF]; exact hp⟩
    · rintro ⟨h, hg, hp⟩
      rwa [(good_spec ha rfl h hg).1] at hp

#print axioms Describability.Hyper.hyperarithmetic_Hs

/-- The Δ¹₁ (hyperarithmetic) functions are closed under relative computability: if the graph of
X is Δ¹₁ and f ≤_T X, then the graph of f is Δ¹₁ too. Formalization tool for the Suslin–Kleene
theorem. -/
theorem hyperarithmetic_of_recIn {X f : ℕ → ℕ} (hX : Hyperarithmetic X) (hf : RecIn X f) :
    Hyperarithmetic f := by
  obtain ⟨D, hD, hs⟩ := hf
  -- "y = X": for every i, (i, y i) ∈ graph of X
  have hG : S11 fun (p : ℕ × ℕ) (_ : ℕ → ℕ) => p ∈ {p : ℕ × ℕ | X p.1 = p.2} :=
    (sigma11_iff_S11 _).1 hX.1
  have hyX : S11 fun (_ : ℕ × ℕ) (y : ℕ → ℕ) => ∀ i, X i = y i := by
    have h1 : S11 fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (y : ℕ → ℕ) => y q.1.2 = q.2 ∧ X q.1.2 = q.2 := by
      refine S11.and (S11.of_op ?_) ((hG.comp (f := fun q : ((ℕ × ℕ) × ℕ) × ℕ => (q.1.2, q.2))
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)).of_iff
          fun _ _ => Iff.rfl)
      have := (dl_atom (γ := ((ℕ × ℕ) × ℕ) × ℕ) (R := fun q a => decide (a = q.2))
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).1
      obtain ⟨R, hR, hRs⟩ := this
      -- the atom itself is open
      exact (Op.atom (E := fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (σ : List ℕ) =>
        decide (σ.getD q.1.2 0 = q.2)) (Primrec.eq.decide.to_comp.comp
          ((Primrec.list_getD 0).to_comp.comp Computable.snd (Computable.snd.comp
            (Computable.fst.comp Computable.fst))) (Computable.snd.comp Computable.fst))
          (p := fun q => q.1.2 + 1) (Primrec.succ.to_comp.comp (Computable.snd.comp
            Computable.fst))).of_iff fun q y => by
        rw [getD_prefN y (Nat.lt_succ_self _)]; simp
    exact (h1.exists.forall).of_iff fun c y => by
      constructor
      · intro H i
        obtain ⟨m, h1, h2⟩ := H i
        rw [h1, h2]
      · intro H i
        exact ⟨y i, rfl, H i⟩
  have hOp : ∀ {γ : Type} [Primcodable γ] {n m : γ → ℕ} (_ : Computable n) (_ : Computable m),
      S11 fun (c : γ) (y : ℕ → ℕ) => ∃ L, D (n c) (m c) (prefN y L) = true := by
    intro γ _ n m hn hm
    exact S11.of_op ⟨fun (_ : γ) (t : ℕ) => t, fun c _ σ => D (n c) (m c) σ, Computable.snd,
      hD.comp (Computable.pair (hn.comp Computable.fst) (Computable.pair
        (hm.comp Computable.fst) (Computable.snd.comp Computable.snd))),
      fun c y => Iff.rfl⟩
  refine ⟨?_, ?_⟩
  · convert sigma11_exists_fun (hyX.and (hOp Computable.fst Computable.snd)) using 1
    ext p
    simp only [Set.mem_ofPred_eq]
    rw [hs]
    constructor
    · rintro ⟨L, hL⟩; exact ⟨X, fun _ => rfl, L, hL⟩
    · rintro ⟨y, hy, L, hL⟩
      rw [show y = X from funext fun i => (hy i).symm] at hL
      exact ⟨L, hL⟩
  · have hne : S11 fun (p : ℕ × ℕ) (y : ℕ → ℕ) =>
        ∃ m', m' ≠ p.2 ∧ ∃ L, D p.1 m' (prefN y L) = true := by
      have hA : S11 fun (q : (ℕ × ℕ) × ℕ) (y : ℕ → ℕ) =>
          q.2 ≠ q.1.2 ∧ ∃ L, D q.1.1 q.2 (prefN y L) = true := by
        refine S11.and ?_ (hOp (γ := (ℕ × ℕ) × ℕ) (n := fun q => q.1.1)
          (m := fun q => q.2) (Computable.fst.comp Computable.fst) Computable.snd)
        exact S11.of_op ((Op.atom (E := fun (q : (ℕ × ℕ) × ℕ) (_ : List ℕ) => !decide (q.2 = q.1.2))
          (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.snd.comp
            Computable.fst) (Computable.snd.comp (Computable.fst.comp Computable.fst))))
          (Computable.const 0)).of_iff fun _ _ => by simp)
      exact (S11.exists hA).of_iff fun _ _ => Iff.rfl
    convert sigma11_exists_fun (hyX.and hne) using 1
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      refine ⟨X, fun _ => rfl, f p.1, hp, (hs _ _).1 rfl⟩
    · rintro ⟨y, hy, m', hm', L, hL⟩
      rw [show y = X from funext fun i => (hy i).symm] at hL
      have := (hs _ _).2 ⟨L, hL⟩
      rw [this]; exact hm'

#print axioms Describability.Hyper.hyperarithmetic_of_recIn

/-- In the paper: "hyperarithmetic" — one direction of the Suslin–Kleene theorem: if f is
hyperarithmetic according to the hyperarithmetic hierarchy (f ≤_T H(a), a ∈ O), then it is so in
the formalized sense as well (its graph is Δ¹₁). -/
theorem hyperarithmetic_of_HYP {f : ℕ → ℕ} (hf : HYP f) : Hyperarithmetic f := by
  obtain ⟨a, ha, hrec⟩ := hf
  exact hyperarithmetic_of_recIn (hyperarithmetic_Hs ha) hrec

#print axioms Describability.Hyper.hyperarithmetic_of_HYP

end Describability.Hyper
