import Describability.Hyperarithmetic2

/-!
# W and Kleene's O are Π¹₁-complete

In the paper: the proof of Corollary 15 refers to W and Kleene's O ("W and O are not
hyperarithmetic"). `Hyp3.lean` proves that both are Π¹₁-hard (`pi11_hard_W`, `pi11_hard_O`).
Here we prove the missing half: **W ∈ Π¹₁** and **O ∈ Π¹₁**, i.e. their complements are Σ¹₁
(in Kleene normal form). Hence both are **Π¹₁-complete** (`pi11_complete_W`,
`pi11_complete_O`).

**W.** e ∉ W ⇔ φₑ is not a total 0–1 valued function, or the relation is not a linear order
(these are arithmetical conditions), or the strict part has an infinite descending sequence
(∃h ∈ ℕ^ℕ ∀n: h(n+1) <ₑ h(n)). This is Σ¹₁.

**O.** The inductive predicate `OK` is the least set (of pairs: ⟨o, x⟩, o = 0 for "none",
o = b + 1 for "some b") that is closed under the six constructors. In the limit constructors the
∀f quantifier can be eliminated, since f = φₑ is unique; thus closedness is an arithmetical
condition on the function h coding the set (`ClosedO`). Therefore x ∉ O ⇔ ∃h (h closed ∧
⟨0, x⟩ ∉ h), which is Σ¹₁.
-/

namespace Describability.Hyper

open Nat.Partrec (Code)
open Describability.Normal

/-! ## Auxiliary tools -/

section Atoms

variable {γ : Type} [Primcodable γ]

-- Auxiliary lemma for the Π¹₁-completeness of W and O; no separate counterpart in the paper (formalization tool).
theorem dl_rel {e a b : γ → ℕ} (he : Computable e) (ha : Computable a) (hb : Computable b) :
    Dl fun c (_ : ℕ → ℕ) => relOf (e c) (a c) (b c) :=
  (dl_eval he (Primrec₂.natPair.to_comp.comp ha hb) (Computable.const 1)).of_iff
    fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_rel

-- Auxiliary lemma for the Π¹₁-completeness of W and O; no separate counterpart in the paper (formalization tool).
theorem dl_hval {p : γ → ℕ} (hp : Computable p) {v : γ → ℕ} (hv : Computable v) :
    Dl fun c h => h (p c) = v c :=
  (dl_atom2 (R := fun c a _ => decide (a = v c)) (Primrec.eq.decide.to_comp.comp
    (Computable.fst.comp Computable.snd) (hv.comp Computable.fst)) hp hp).of_iff
    fun _ _ => by simp

#print axioms Describability.Hyper.dl_hval

end Atoms

/-! ## W ∈ Π¹₁ -/

/-- The arithmetical part of the definition of W: total, 0–1 valued, and a reflexive linear
order on its field. -/
def WArith (e : ℕ) : Prop :=
  (∀ x, ∃ v, v ≤ 1 ∧ v ∈ (Denumerable.ofNat Code e).eval x) ∧
  (∀ a b, relOf e a b → relOf e a a ∧ relOf e b b) ∧
  (∀ a b, relOf e a b → relOf e b a → a = b) ∧
  (∀ a b c, relOf e a b → relOf e b c → relOf e a c) ∧
  (∀ a b, relOf e a a → relOf e b b → relOf e a b ∨ relOf e b a)

/-- h is an infinite descending sequence in the strict part. -/
def WDesc (e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ n, ∃ a b, h (n + 1) = a ∧ h n = b ∧ relOf e a b ∧ a ≠ b

-- Auxiliary lemma for W ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem dl_WArith : Dl fun (e : ℕ) (_ : ℕ → ℕ) => WArith e := by
  -- totality: q = ((e, x), v)
  have t1 : Dl fun (q : (ℕ × ℕ) × ℕ) (_ : ℕ → ℕ) =>
      q.2 ≤ 1 ∧ q.2 ∈ (Denumerable.ofNat Code q.1.1).eval q.1.2 :=
    (dl_prop (p := fun q : (ℕ × ℕ) × ℕ => q.2 ≤ 1) (Primrec.nat_le.decide.to_comp.comp
      Computable.snd (Computable.const 1))).and
      (dl_eval (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
        Computable.snd)
  have e2 : Computable fun q : (ℕ × ℕ) × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have a2 : Computable fun q : (ℕ × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have b2 : Computable fun q : (ℕ × ℕ) × ℕ => q.2 := Computable.snd
  -- A1, A2, A4: q = ((e, a), b)
  have A1 : Dl fun (q : (ℕ × ℕ) × ℕ) (_ : ℕ → ℕ) => relOf q.1.1 q.1.2 q.2 →
      relOf q.1.1 q.1.2 q.1.2 ∧ relOf q.1.1 q.2 q.2 :=
    (dl_rel e2 a2 b2).imp ((dl_rel e2 a2 a2).and (dl_rel e2 b2 b2))
  have A2 : Dl fun (q : (ℕ × ℕ) × ℕ) (_ : ℕ → ℕ) => relOf q.1.1 q.1.2 q.2 →
      relOf q.1.1 q.2 q.1.2 → q.1.2 = q.2 :=
    (dl_rel e2 a2 b2).imp ((dl_rel e2 b2 a2).imp (dl_prop (p := fun q : (ℕ × ℕ) × ℕ =>
      q.1.2 = q.2) (Primrec.eq.decide.to_comp.comp a2 b2)))
  have A4 : Dl fun (q : (ℕ × ℕ) × ℕ) (_ : ℕ → ℕ) => relOf q.1.1 q.1.2 q.1.2 →
      relOf q.1.1 q.2 q.2 → relOf q.1.1 q.1.2 q.2 ∨ relOf q.1.1 q.2 q.1.2 :=
    (dl_rel e2 a2 a2).imp ((dl_rel e2 b2 b2).imp ((dl_rel e2 a2 b2).or (dl_rel e2 b2 a2)))
  -- A3: q = (((e, a), b), c)
  have e3 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have a3 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have b3 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have c3 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := Computable.snd
  have A3 : Dl fun (q : ((ℕ × ℕ) × ℕ) × ℕ) (_ : ℕ → ℕ) => relOf q.1.1.1 q.1.1.2 q.1.2 →
      relOf q.1.1.1 q.1.2 q.2 → relOf q.1.1.1 q.1.1.2 q.2 :=
    (dl_rel e3 a3 b3).imp ((dl_rel e3 b3 c3).imp (dl_rel e3 a3 c3))
  exact ((Dl.forall (Dl.exists t1)).and ((Dl.forall (Dl.forall A1)).and
    ((Dl.forall (Dl.forall A2)).and ((Dl.forall (Dl.forall (Dl.forall A3))).and
      (Dl.forall (Dl.forall A4)))))).of_iff fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_WArith

-- Auxiliary lemma for W ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem dl_WDesc : Dl fun (e : ℕ) h => WDesc e h := by
  -- q = (((e, n), a), b)
  have e4 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have n4 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have a4 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have b4 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := Computable.snd
  have hin : Dl fun (q : ((ℕ × ℕ) × ℕ) × ℕ) h => h (q.1.1.2 + 1) = q.1.2 ∧ h q.1.1.2 = q.2 ∧
      relOf q.1.1.1 q.1.2 q.2 ∧ q.1.2 ≠ q.2 :=
    (dl_hval (Computable.succ.comp n4) a4).and ((dl_hval n4 b4).and ((dl_rel e4 a4 b4).and
      (dl_prop (p := fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 = q.2)
        (Primrec.eq.decide.to_comp.comp a4 b4)).not))
  exact (Dl.forall (Dl.exists (Dl.exists hin))).of_iff fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_WDesc

-- Auxiliary lemma for W ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem not_mem_W_iff (e : ℕ) : e ∉ W ↔ ∃ h, ¬ WArith e ∨ WDesc e h := by
  have hwf : (WellFounded fun a b => relOf e a b ∧ a ≠ b) ↔ ¬ ∃ h, WDesc e h := by
    rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype]
    simp only [WDesc, exists_and_left, exists_eq_left', not_exists]
  simp only [W, Set.mem_ofPred_eq, IsWellOrdering, WArith, hwf]
  constructor
  · intro H
    by_cases hA : (∀ x, ∃ v, v ≤ 1 ∧ v ∈ (Denumerable.ofNat Code e).eval x) ∧
        (∀ a b, relOf e a b → relOf e a a ∧ relOf e b b) ∧
        (∀ a b, relOf e a b → relOf e b a → a = b) ∧
        (∀ a b c, relOf e a b → relOf e b c → relOf e a c) ∧
        (∀ a b, relOf e a a → relOf e b b → relOf e a b ∨ relOf e b a)
    · have : ∃ h, WDesc e h := by
        by_contra hn
        exact H ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hn⟩
      obtain ⟨h, hh⟩ := this
      exact ⟨h, Or.inr hh⟩
    · exact ⟨fun _ => 0, Or.inl hA⟩
  · rintro ⟨h, hh⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hh with hh | hh
    · exact hh ⟨h1, h2, h3, h4, h5⟩
    · exact h6 ⟨h, hh⟩

#print axioms Describability.Hyper.not_mem_W_iff

/-- In the paper: about W, which appears in the proof of Corollary 15 (see `Hyp2.lean`).
**W ∈ Π¹₁**: its complement is Σ¹₁ (in Kleene normal form). -/
theorem pi11_W : Pi11 W := by
  have h := sigma11_exists_fun (dl_WArith.not.or dl_WDesc).1
  show Sigma11 Wᶜ
  convert h using 1
  ext e
  exact not_mem_W_iff e

#print axioms Describability.Hyper.pi11_W

/-! ## O ∈ Π¹₁ -/

/-- "⟨o, x⟩ is in the set coded by h" (o = 0: none, o = b + 1: some b). -/
def XO (h : ℕ → ℕ) (o x : ℕ) : Prop := h (Nat.pair o x) = 0

/-- The condition of the limit constructors for the index e, with respect to the set coded by h
(using the values of φₑ directly instead of f = φₑ). -/
def LimOK (h : ℕ → ℕ) (e : ℕ) : Prop :=
  (∀ n, ∃ v, v ∈ (Denumerable.ofNat Code e).eval n ∧ XO h 0 v) ∧
  ∀ n v w, v ∈ (Denumerable.ofNat Code e).eval n →
    w ∈ (Denumerable.ofNat Code e).eval (n + 1) → XO h (v + 1) w

/-- The set coded by h is closed under the six constructors of `OK`. -/
def ClosedO (h : ℕ → ℕ) : Prop :=
  XO h 0 1 ∧
  (∀ a, XO h 0 a → XO h 0 (2 ^ a)) ∧
  (∀ a, XO h 0 a → XO h (a + 1) (2 ^ a)) ∧
  (∀ a b, XO h 0 a → XO h (b + 1) a → XO h (b + 1) (2 ^ a)) ∧
  (∀ e, LimOK h e → XO h 0 (3 * 5 ^ e)) ∧
  (∀ e n v, LimOK h e → v ∈ (Denumerable.ofNat Code e).eval n → XO h (v + 1) (3 * 5 ^ e)) ∧
  (∀ e n v b, LimOK h e → v ∈ (Denumerable.ofNat Code e).eval n → XO h (b + 1) v →
    XO h (b + 1) (3 * 5 ^ e))

/-- The code of an `Option ℕ` index. -/
def encO : Option ℕ → ℕ
  | none => 0
  | some b => b + 1

/-- Decoding an `Option ℕ` index. -/
def decO : ℕ → Option ℕ
  | 0 => none
  | b + 1 => some b

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
/-- Every closed set contains the relation `OK`. -/
theorem closedO_sound {h : ℕ → ℕ} (hc : ClosedO h) {o : Option ℕ} {x : ℕ} (hx : OK o x) :
    XO h (encO o) x := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  have lim : ∀ (e : ℕ) (f : ℕ → ℕ), (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) →
      (∀ n, XO h 0 (f n)) → (∀ n, XO h (f n + 1) (f (n + 1))) → LimOK h e := by
    intro e f hf h1 h2
    refine ⟨fun n => ⟨f n, hf n, h1 n⟩, fun n v w hv hw => ?_⟩
    rw [Part.mem_unique hv (hf n), Part.mem_unique hw (hf (n + 1))]
    exact h2 n
  induction hx with
  | one => exact c1
  | succ _ ih => exact c2 _ ih
  | succLt _ ih => exact c3 _ ih
  | succLtTrans _ _ ih1 ih2 => exact c4 _ _ ih1 ih2
  | lim f hf _ _ ih1 ih2 => exact c5 _ (lim _ f hf ih1 ih2)
  | limLt f n hf _ _ ih1 ih2 => exact c6 _ n (f n) (lim _ f hf ih1 ih2) (hf n)
  | limLtTrans f n hf _ _ _ ih1 ih2 ih3 =>
    exact c7 _ n (f n) _ (lim _ f hf ih1 ih2) (hf n) ih3

#print axioms Describability.Hyper.closedO_sound

open Classical in
/-- The code of the relation `OK`. -/
noncomputable def hO (k : ℕ) : ℕ := if OK (decO k.unpair.1) k.unpair.2 then 0 else 1

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem XO_hO (o x : ℕ) : XO hO o x ↔ OK (decO o) x := by
  simp only [XO, hO]
  split_ifs with h <;> simp only [Nat.unpair_pair] at h <;> simp [h]

#print axioms Describability.Hyper.XO_hO

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
/-- The limit condition for the code of `OK`: there is a sequence f = φₑ satisfying the
conditions of the constructor. -/
theorem limOK_hO {e : ℕ} (hl : LimOK hO e) :
    ∃ f : ℕ → ℕ, (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) ∧ (∀ n, OK none (f n)) ∧
      (∀ n, OK (some (f n)) (f (n + 1))) := by
  choose f hf h1 using hl.1
  refine ⟨f, hf, fun n => (XO_hO 0 _).1 (h1 n), fun n => ?_⟩
  exact (XO_hO (f n + 1) _).1 (hl.2 n (f n) (f (n + 1)) (hf n) (hf (n + 1)))

#print axioms Describability.Hyper.limOK_hO

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
/-- The code of the relation `OK` is closed. -/
theorem closedO_hO : ClosedO hO := by
  simp only [ClosedO, XO_hO]
  refine ⟨OK.one, fun a ha => OK.succ ha, fun a ha => OK.succLt ha,
    fun a b ha hb => OK.succLtTrans ha hb, fun e hl => ?_, fun e n v hl hv => ?_,
    fun e n v b hl hv hb => ?_⟩
  · obtain ⟨f, hf, h1, h2⟩ := limOK_hO hl
    exact OK.lim f hf h1 h2
  · obtain ⟨f, hf, h1, h2⟩ := limOK_hO hl
    rw [Part.mem_unique hv (hf n)]
    exact OK.limLt f n hf h1 h2
  · obtain ⟨f, hf, h1, h2⟩ := limOK_hO hl
    rw [Part.mem_unique hv (hf n)] at hb
    exact OK.limLtTrans f n hf h1 h2 hb

#print axioms Describability.Hyper.closedO_hO

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
/-- So O is the "none" slice of the least closed set. -/
theorem not_mem_O_iff (x : ℕ) : x ∉ KleeneO ↔ ∃ h, ClosedO h ∧ ¬ XO h 0 x := by
  constructor
  · intro hx
    exact ⟨hO, closedO_hO, fun h => hx ((XO_hO 0 x).1 h)⟩
  · rintro ⟨h, hc, hx⟩ hO'
    exact hx (closedO_sound hc (o := none) hO')

#print axioms Describability.Hyper.not_mem_O_iff

section DlO

variable {γ : Type} [Primcodable γ]

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem dl_XO {o x : γ → ℕ} (ho : Computable o) (hx : Computable x) :
    Dl fun c h => XO h (o c) (x c) :=
  (dl_hval (Primrec₂.natPair.to_comp.comp ho hx) (Computable.const 0)).of_iff
    fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_XO

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem dl_limOK {e : γ → ℕ} (he : Computable e) : Dl fun c h => LimOK h (e c) := by
  -- first part: q = ((c, n), v)
  have l1 : Dl fun (q : (γ × ℕ) × ℕ) h =>
      q.2 ∈ (Denumerable.ofNat Code (e q.1.1)).eval q.1.2 ∧ XO h 0 q.2 :=
    (dl_eval (he.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst)
      Computable.snd).and (dl_XO (Computable.const 0) Computable.snd)
  -- second part: q = (((c, n), v), w)
  have eq : Computable fun q : ((γ × ℕ) × ℕ) × ℕ => e q.1.1.1 :=
    he.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have nq : Computable fun q : ((γ × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have vq : Computable fun q : ((γ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have l2 : Dl fun (q : ((γ × ℕ) × ℕ) × ℕ) h =>
      q.1.2 ∈ (Denumerable.ofNat Code (e q.1.1.1)).eval q.1.1.2 →
      q.2 ∈ (Denumerable.ofNat Code (e q.1.1.1)).eval (q.1.1.2 + 1) → XO h (q.1.2 + 1) q.2 :=
    (dl_eval eq nq vq).imp ((dl_eval eq (Computable.succ.comp nq) Computable.snd).imp
      (dl_XO (Computable.succ.comp vq) Computable.snd))
  exact ((Dl.forall (Dl.exists l1)).and (Dl.forall (Dl.forall (Dl.forall l2)))).of_iff
    fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_limOK

end DlO

-- Auxiliary lemma for O ∈ Π¹₁; no separate counterpart in the paper (formalization tool).
theorem dl_closedO : Dl fun (_ : ℕ) h => ClosedO h := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have p2 : ∀ {γ : Type} [Primcodable γ] {a : γ → ℕ}, Computable a →
      Computable fun c => 2 ^ a c := fun ha => hpow.to_comp.comp (Computable.const 2) ha
  have p35 : ∀ {γ : Type} [Primcodable γ] {a : γ → ℕ}, Computable a →
      Computable fun c => 3 * 5 ^ a c := fun ha =>
    Primrec.nat_mul.to_comp.comp (Computable.const 3) (hpow.to_comp.comp (Computable.const 5) ha)
  have z : ∀ {γ : Type} [Primcodable γ], Computable fun _ : γ => (0 : ℕ) :=
    Computable.const 0
  -- 1.
  have c1 : Dl fun (_ : ℕ) h => XO h 0 1 := dl_XO z (Computable.const 1)
  -- 2., 3.: q = (x, a)
  have c2 : Dl fun (q : ℕ × ℕ) h => XO h 0 q.2 → XO h 0 (2 ^ q.2) :=
    (dl_XO z Computable.snd).imp (dl_XO z (p2 Computable.snd))
  have c3 : Dl fun (q : ℕ × ℕ) h => XO h 0 q.2 → XO h (q.2 + 1) (2 ^ q.2) :=
    (dl_XO z Computable.snd).imp (dl_XO (Computable.succ.comp Computable.snd)
      (p2 Computable.snd))
  -- 4.: q = ((x, a), b)
  have a4 : Computable fun q : (ℕ × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have b4 : Computable fun q : (ℕ × ℕ) × ℕ => q.2 + 1 := Computable.succ.comp Computable.snd
  have c4 : Dl fun (q : (ℕ × ℕ) × ℕ) h => XO h 0 q.1.2 → XO h (q.2 + 1) q.1.2 →
      XO h (q.2 + 1) (2 ^ q.1.2) :=
    (dl_XO z a4).imp ((dl_XO b4 a4).imp (dl_XO b4 (p2 a4)))
  -- 5.: q = (x, e)
  have c5 : Dl fun (q : ℕ × ℕ) h => LimOK h q.2 → XO h 0 (3 * 5 ^ q.2) :=
    (dl_limOK Computable.snd).imp (dl_XO z (p35 Computable.snd))
  -- 6.: q = (((x, e), n), v)
  have e6 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have n6 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have c6 : Dl fun (q : ((ℕ × ℕ) × ℕ) × ℕ) h => LimOK h q.1.1.2 →
      q.2 ∈ (Denumerable.ofNat Code q.1.1.2).eval q.1.2 → XO h (q.2 + 1) (3 * 5 ^ q.1.1.2) :=
    (dl_limOK e6).imp ((dl_eval e6 n6 Computable.snd).imp
      (dl_XO (Computable.succ.comp Computable.snd) (p35 e6)))
  -- 7.: q = ((((x, e), n), v), b)
  have e7 : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have n7 : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have v7 : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 :=
    Computable.snd.comp Computable.fst
  have b7 : Computable fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2 + 1 :=
    Computable.succ.comp Computable.snd
  have c7 : Dl fun (q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) h => LimOK h q.1.1.1.2 →
      q.1.2 ∈ (Denumerable.ofNat Code q.1.1.1.2).eval q.1.1.2 → XO h (q.2 + 1) q.1.2 →
      XO h (q.2 + 1) (3 * 5 ^ q.1.1.1.2) :=
    (dl_limOK e7).imp ((dl_eval e7 n7 v7).imp ((dl_XO b7 v7).imp (dl_XO b7 (p35 e7))))
  exact (c1.and ((Dl.forall c2).and ((Dl.forall c3).and ((Dl.forall (Dl.forall c4)).and
    ((Dl.forall c5).and ((Dl.forall (Dl.forall (Dl.forall c6))).and
      (Dl.forall (Dl.forall (Dl.forall (Dl.forall c7)))))))))).of_iff fun _ _ => Iff.rfl

#print axioms Describability.Hyper.dl_closedO

/-- In the paper: about Kleene's O, which appears in the proof of Corollary 15 (see `Hyp3.lean`).
**O ∈ Π¹₁**: its complement is Σ¹₁ (in Kleene normal form). -/
theorem pi11_O : Pi11 KleeneO := by
  have h := sigma11_exists_fun (dl_closedO.and (dl_XO (Computable.const 0) Computable.id).not).1
  show Sigma11 KleeneOᶜ
  convert h using 1
  ext x
  exact not_mem_O_iff x

#print axioms Describability.Hyper.pi11_O

/-! ## Π¹₁-completeness -/

/-- In the paper: "W is not hyperarithmetic" in the proof of Corollary 15; more strongly:
**W is Π¹₁-complete** — it is Π¹₁, and every Π¹₁ set reduces to it by a computable function. -/
theorem pi11_complete_W :
    Pi11 W ∧ ∀ A : Set ℕ, Pi11 A → ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, n ∈ A ↔ g n ∈ W :=
  ⟨pi11_W, fun _ hA => pi11_hard_W hA⟩

#print axioms Describability.Hyper.pi11_complete_W

/-- In the paper: "O is not hyperarithmetic either" in the proof of Corollary 15; more strongly:
**Kleene's O is Π¹₁-complete** — it is Π¹₁, and every Π¹₁ set reduces to it by a computable
function. -/
theorem pi11_complete_O :
    Pi11 KleeneO ∧ ∀ A : Set ℕ, Pi11 A → ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, n ∈ A ↔ g n ∈ KleeneO :=
  ⟨pi11_O, fun _ hA => pi11_hard_O hA⟩

#print axioms Describability.Hyper.pi11_complete_O

end Describability.Hyper
