import Describability.NormalForm2

/-!
# The hyperarithmetic hierarchy, part 1: Kleene's O, jump, H-sets

In the paper: Theorem 14(b), Corollary 15 — "hyperarithmetic" (Sacks, 1990). The formalization
defines a hyperarithmetic function by its graph being Δ¹₁ (`Hyperarithmetic`); the usual
definition is built on the hyperarithmetic hierarchy. This series of files builds the hierarchy and
proves the **Suslin–Kleene theorem**: the two coincide (`Hyperarithmetic5`).

**Definitions.**
* *Relative computability* (`RecIn X f`, f ≤_T X): the graph of f is Σ⁰₁ in X — there is a
  computable D with f(n) = m ⇔ ∃L D(n, m, X↾L). (For total f this is the usual "use" form of an
  oracle Turing machine.)
* *Jump* (`JumpSet X`, X′): ⟨e, y⟩ ∈ X′ ⇔ ∃L ∃s: the program with code e outputs 1 on input
  ⟨y, ⌜X↾L⌝⟩ within s steps. (Every set that is Σ⁰₁ in X reduces to it.)
* *H-sets* (`Hs`) by well-founded recursion along <_O: H(1) = ∅, H(2^a) = H(a)′,
  H(3·5^e) = {⟨u, v⟩ | u <_O 3·5^e, v ∈ H(u)} (as characteristic functions).
* *Hyperarithmetic according to the hierarchy* (`HYP f`): f ≤_T H(a) for some a ∈ O.
-/

namespace Describability.Hyper

open Nat.Partrec (Code)
open Describability.Normal

/-! ## Kleene's O: basic facts -/

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem OK_ne_zero {o : Option ℕ} {x : ℕ} (h : OK o x) : x ≠ 0 := by
  cases h <;> first | omega | positivity

#print axioms Describability.Hyper.OK_ne_zero

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem OK_some_mem {o : Option ℕ} {x : ℕ} (h : OK o x) :
    ∀ b, o = some b → OK none b ∧ OK none x := by
  induction h with
  | one => intro b hb; cases hb
  | succ _ _ => intro b hb; cases hb
  | succLt ha => intro b hb; cases hb; exact ⟨ha, OK.succ ha⟩
  | succLtTrans ha _ _ ih => intro b hb; exact ⟨(ih b hb).1, OK.succ ha⟩
  | lim _ _ _ _ _ _ => intro b hb; cases hb
  | limLt f n hf hO hlt _ _ => intro b hb; cases hb; exact ⟨hO n, OK.lim f hf hO hlt⟩
  | limLtTrans f n hf hO hlt _ _ _ ih => intro b hb; exact ⟨(ih b hb).1, OK.lim f hf hO hlt⟩

#print axioms Describability.Hyper.OK_some_mem

/-- u <_O x. -/
def ltO (u x : ℕ) : Prop := OK (some u) x

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem ltO_mem {u x : ℕ} (h : ltO u x) : OK none u ∧ OK none x := OK_some_mem h u rfl

#print axioms Describability.Hyper.ltO_mem

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem two_pow_ne_one {w : ℕ} (hw : w ≠ 0) : 2 ^ w ≠ 1 := by
  intro h
  have := Nat.pow_right_injective (le_refl 2) (h.trans (pow_zero 2).symm)
  exact hw this

#print axioms Describability.Hyper.two_pow_ne_one

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem three_mul_pow_ne_one (e : ℕ) : 3 * 5 ^ e ≠ 1 := by
  have : 1 ≤ 5 ^ e := Nat.one_le_pow _ _ (by norm_num)
  omega

#print axioms Describability.Hyper.three_mul_pow_ne_one

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem one_eq_two_pow_absurd {a : ℕ} (hx : 1 = 2 ^ a) (ha : OK none a) : False := by
  have : a = 0 := by
    by_contra ha0; exact two_pow_ne_one ha0 hx.symm
  subst this; exact OK_ne_zero ha rfl

#print axioms Describability.Hyper.one_eq_two_pow_absurd

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem not_ltO_one (u : ℕ) : ¬ ltO u 1 := by
  intro h
  generalize hx : (1 : ℕ) = x at h
  cases h with
  | succLt ha => exact one_eq_two_pow_absurd hx ha
  | succLtTrans ha _ => exact one_eq_two_pow_absurd hx ha
  | limLt => exact three_mul_pow_ne_one _ hx.symm
  | limLtTrans => exact three_mul_pow_ne_one _ hx.symm

#print axioms Describability.Hyper.not_ltO_one

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem mem_O_two_pow {w : ℕ} (hw : w ≠ 0) (h : OK none (2 ^ w)) : OK none w := by
  generalize hx : 2 ^ w = x at h
  cases h with
  | one => exact absurd hx (two_pow_ne_one hw)
  | succ ha => rwa [Nat.pow_right_injective (le_refl 2) hx]
  | lim => exact absurd hx.symm (three_mul_pow_ne_two_pow _ _)

#print axioms Describability.Hyper.mem_O_two_pow

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem ltO_two_pow_iff {u w : ℕ} (hw : OK none w) : ltO u (2 ^ w) ↔ u = w ∨ ltO u w := by
  constructor
  · intro h
    generalize hx : 2 ^ w = x at h
    cases h with
    | succLt _ => exact Or.inl (Nat.pow_right_injective (le_refl 2) hx).symm
    | succLtTrans _ h2 =>
      rw [← Nat.pow_right_injective (le_refl 2) hx] at h2
      exact Or.inr h2
    | limLt => exact absurd hx.symm (three_mul_pow_ne_two_pow _ _)
    | limLtTrans => exact absurd hx.symm (three_mul_pow_ne_two_pow _ _)
  · rintro (rfl | h)
    · exact OK.succLt hw
    · exact OK.succLtTrans hw h

#print axioms Describability.Hyper.ltO_two_pow_iff

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem mem_O_lim {e : ℕ} (h : OK none (3 * 5 ^ e)) :
    ∃ f : ℕ → ℕ, (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) ∧ (∀ n, OK none (f n)) ∧
      ∀ n, OK (some (f n)) (f (n + 1)) := by
  generalize hx : 3 * 5 ^ e = x at h
  cases h with
  | one => exact absurd hx (three_mul_pow_ne_one e)
  | succ => exact absurd hx (three_mul_pow_ne_two_pow _ _)
  | lim f hf hO hlt =>
    have he := Nat.pow_right_injective (by norm_num : 2 ≤ 5)
      (Nat.eq_of_mul_eq_mul_left (by norm_num) hx)
    subst he
    exact ⟨f, hf, hO, hlt⟩

#print axioms Describability.Hyper.mem_O_lim

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem eq_of_mem_eval {e : ℕ} {f g : ℕ → ℕ} (hf : ∀ n, f n ∈ (Denumerable.ofNat Code e).eval n)
    (hg : ∀ n, g n ∈ (Denumerable.ofNat Code e).eval n) : f = g :=
  funext fun n => Part.mem_unique (hf n) (hg n)

#print axioms Describability.Hyper.eq_of_mem_eval

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem ltO_lim_iff {u e : ℕ} {f : ℕ → ℕ} (hf : ∀ n, f n ∈ (Denumerable.ofNat Code e).eval n)
    (hO : ∀ n, OK none (f n)) (hlt : ∀ n, OK (some (f n)) (f (n + 1))) :
    ltO u (3 * 5 ^ e) ↔ ∃ n, u = f n ∨ ltO u (f n) := by
  constructor
  · intro h
    generalize hx : 3 * 5 ^ e = x at h
    cases h with
    | succLt => exact absurd hx (three_mul_pow_ne_two_pow _ _)
    | succLtTrans => exact absurd hx (three_mul_pow_ne_two_pow _ _)
    | limLt g n hg _ _ =>
      have he := Nat.pow_right_injective (by norm_num : 2 ≤ 5)
        (Nat.eq_of_mul_eq_mul_left (by norm_num) hx)
      subst he
      rw [eq_of_mem_eval hg hf]
      exact ⟨n, Or.inl rfl⟩
    | limLtTrans g n hg _ _ h2 =>
      have he := Nat.pow_right_injective (by norm_num : 2 ≤ 5)
        (Nat.eq_of_mul_eq_mul_left (by norm_num) hx)
      subst he
      rw [eq_of_mem_eval hg hf] at h2
      exact ⟨n, Or.inr h2⟩
  · rintro ⟨n, rfl | h⟩
    · exact OK.limLt f n hf hO hlt
    · exact OK.limLtTrans f n hf hO hlt h

#print axioms Describability.Hyper.ltO_lim_iff

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The relation <_O is well-founded (outside O there is no <_O-smaller element). -/
theorem wf_ltO : WellFounded ltO := by
  have key : ∀ o x, OK o x → o = none → Acc ltO x := by
    intro o x h
    induction h with
    | one => intro _; exact Acc.intro _ fun u hu => absurd hu (not_ltO_one u)
    | @succ a ha iha =>
      intro _
      refine Acc.intro _ fun u hu => ?_
      rcases (ltO_two_pow_iff ha).1 hu with rfl | hu'
      · exact iha rfl
      · exact (iha rfl).inv hu'
    | succLt => intro h; cases h
    | succLtTrans => intro h; cases h
    | @lim e f hf hO hlt ihO _ =>
      intro _
      refine Acc.intro _ fun u hu => ?_
      obtain ⟨n, rfl | hu'⟩ := (ltO_lim_iff hf hO hlt).1 hu
      · exact ihO n rfl
      · exact (ihO n rfl).inv hu'
    | limLt => intro h; cases h
    | limLtTrans => intro h; cases h
  refine ⟨fun x => ?_⟩
  by_cases hx : OK none x
  · exact key _ _ hx rfl
  · exact Acc.intro _ fun u hu => absurd (ltO_mem hu).2 hx

#print axioms Describability.Hyper.wf_ltO

/-! ## Jump and relative computability -/

/-- The jump of X: ⟨e, y⟩ ∈ X′ ⇔ ∃L ∃s, φₑ(⟨y, ⌜X↾L⌝⟩) = 1 within s steps. -/
def JumpSet (X : ℕ → ℕ) : Set ℕ :=
  {x | ∃ L s, Code.evaln s (Denumerable.ofNat Code x.unpair.1)
    (Nat.pair x.unpair.2 (Encodable.encode (prefN X L))) = some 1}

open Classical in
/-- The characteristic function of the jump. -/
noncomputable def Jf (X : ℕ → ℕ) (x : ℕ) : ℕ := if x ∈ JumpSet X then 1 else 0

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- Universality of the jump: if program c computes D(y, σ) on input ⟨y, ⌜σ⌝⟩
(1 = true), then ⟨c, y⟩ ∈ X′ ⇔ ∃L D(y, X↾L). -/
theorem mem_jumpSet_iff {c : Code} {D : ℕ → List ℕ → Bool}
    (hc : ∀ y σ, c.eval (Nat.pair y (Encodable.encode σ)) = Part.some (D y σ).toNat)
    (X : ℕ → ℕ) (y : ℕ) :
    Nat.pair (Encodable.encode c) y ∈ JumpSet X ↔ ∃ L, D y (prefN X L) = true := by
  simp only [JumpSet, Set.mem_ofPred_eq, Nat.unpair_pair, Denumerable.ofNat_encode]
  constructor
  · rintro ⟨L, s, hs⟩
    have := Code.evaln_sound (Option.mem_def.2 hs)
    rw [hc] at this
    refine ⟨L, ?_⟩
    have h1 := Part.mem_some_iff.1 this
    cases hD : D y (prefN X L)
    · rw [hD] at h1; exact absurd h1 (by decide)
    · rfl
  · rintro ⟨L, hL⟩
    have hin : 1 ∈ c.eval (Nat.pair y (Encodable.encode (prefN X L))) := by
      rw [hc, hL]; exact Part.mem_some _
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hin
    exact ⟨L, s, Option.mem_def.1 hs⟩

#print axioms Describability.Hyper.mem_jumpSet_iff

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The jump depends only on the extension (eval) of the program. -/
theorem mem_jumpSet_congr {c c' : Code} (h : c.eval = c'.eval) (X : ℕ → ℕ) (y : ℕ) :
    Nat.pair (Encodable.encode c) y ∈ JumpSet X ↔ Nat.pair (Encodable.encode c') y ∈ JumpSet X := by
  have key : ∀ c : Code, Nat.pair (Encodable.encode c) y ∈ JumpSet X ↔
      ∃ L, 1 ∈ c.eval (Nat.pair y (Encodable.encode (prefN X L))) := by
    intro c
    simp only [JumpSet, Set.mem_ofPred_eq, Nat.unpair_pair, Denumerable.ofNat_encode]
    constructor
    · rintro ⟨L, s, hs⟩; exact ⟨L, Code.evaln_sound (Option.mem_def.2 hs)⟩
    · rintro ⟨L, hL⟩
      obtain ⟨s, hs⟩ := Code.evaln_complete.1 hL
      exact ⟨L, s, Option.mem_def.1 hs⟩
  rw [key, key, h]

#print axioms Describability.Hyper.mem_jumpSet_congr

/-- f ≤_T X: the graph of f is Σ⁰₁ in X (f(n) = m ⇔ ∃L D(n, m, X↾L), D computable). -/
def RecIn (X f : ℕ → ℕ) : Prop :=
  ∃ D : ℕ → ℕ → List ℕ → Bool, Computable (fun p : ℕ × ℕ × List ℕ => D p.1 p.2.1 p.2.2) ∧
    ∀ n m, f n = m ↔ ∃ L, D n m (prefN X L) = true

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- The oracle is computable from itself. -/
theorem recIn_self (X : ℕ → ℕ) : RecIn X X := by
  refine ⟨fun n m σ => decide (n < σ.length) && decide (σ.getD n 0 = m), ?_, fun n m => ?_⟩
  · have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
    exact (hand.comp (Primrec.nat_lt.decide.comp Primrec.fst (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.snd))) (Primrec.eq.decide.comp ((Primrec.list_getD 0).comp
        (Primrec.snd.comp Primrec.snd) Primrec.fst) (Primrec.fst.comp Primrec.snd))).to_comp
  · constructor
    · rintro rfl
      refine ⟨n + 1, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefN]
      exact ⟨Nat.lt_succ_self n, getD_prefN X (Nat.lt_succ_self n)⟩
    · rintro ⟨L, hL⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefN] at hL
      rw [← hL.2, getD_prefN X hL.1]

#print axioms Describability.Hyper.recIn_self

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
/-- Computable functions are computable from every oracle. -/
theorem recIn_of_computable (X : ℕ → ℕ) {f : ℕ → ℕ} (hf : Computable f) : RecIn X f :=
  ⟨fun n m (_ : List ℕ) => decide (f n = m),
    (Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd) :
      Computable fun p : ℕ × ℕ × List ℕ => decide (f p.1 = p.2.1)),
    fun n m => ⟨fun h => ⟨0, by simpa using h⟩, fun ⟨_, h⟩ => by simpa using h⟩⟩

#print axioms Describability.Hyper.recIn_of_computable

/-! ## The H-sets -/

open Classical in
/-- The H-sets (as characteristic functions), by well-founded recursion along <_O:
H(1) = ∅, H(2^w) = H(w)′, otherwise (limit) H(x) = {⟨u, v⟩ | u <_O x, v ∈ H(u)}. -/
noncomputable def Hs : ℕ → ℕ → ℕ :=
  wf_ltO.fix fun x rec =>
    if x = 1 then fun _ => 0
    else if h : ltO (Nat.log 2 x) x ∧ x = 2 ^ Nat.log 2 x then Jf (rec (Nat.log 2 x) h.1)
    else fun k => if h : ltO k.unpair.1 x then rec k.unpair.1 h k.unpair.2 else 0

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Hs_one : Hs 1 = fun _ => 0 := by
  rw [Hs, WellFounded.fix_eq]
  simp

#print axioms Describability.Hyper.Hs_one

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Hs_two_pow {w : ℕ} (hw : OK none w) : Hs (2 ^ w) = Jf (Hs w) := by
  have hw0 : w ≠ 0 := OK_ne_zero hw
  have hl : Nat.log 2 (2 ^ w) = w := Nat.log_pow (by norm_num) w
  rw [Hs, WellFounded.fix_eq]
  rw [if_neg (two_pow_ne_one hw0)]
  have hc : ltO (Nat.log 2 (2 ^ w)) (2 ^ w) ∧ 2 ^ w = 2 ^ Nat.log 2 (2 ^ w) := by
    rw [hl]; exact ⟨OK.succLt hw, rfl⟩
  rw [dif_pos hc]
  show Jf (Hs (Nat.log 2 (2 ^ w))) = Jf (Hs w)
  rw [hl]

#print axioms Describability.Hyper.Hs_two_pow

open Classical in
-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Hs_lim (e : ℕ) (k : ℕ) :
    Hs (3 * 5 ^ e) k = if ltO k.unpair.1 (3 * 5 ^ e) then Hs k.unpair.1 k.unpair.2 else 0 := by
  rw [Hs, WellFounded.fix_eq]
  rw [if_neg (three_mul_pow_ne_one e)]
  have hc : ¬ (ltO (Nat.log 2 (3 * 5 ^ e)) (3 * 5 ^ e) ∧
      3 * 5 ^ e = 2 ^ Nat.log 2 (3 * 5 ^ e)) := fun h =>
    three_mul_pow_ne_two_pow _ _ h.2
  rw [dif_neg hc]
  by_cases hk : ltO k.unpair.1 (3 * 5 ^ e)
  · simp only [dif_pos hk, if_pos hk]
  · simp only [dif_neg hk, if_neg hk]

#print axioms Describability.Hyper.Hs_lim

-- Auxiliary lemma for the Suslin–Kleene theorem; no separate counterpart in the paper (formalization tool).
theorem Hs_le_one (x k : ℕ) : Hs x k ≤ 1 := by
  induction x using wf_ltO.induction generalizing k with
  | _ x ih =>
    rw [Hs, WellFounded.fix_eq]
    split_ifs with h1 h2
    · simp
    · simp only [Jf]; split_ifs <;> simp
    · dsimp only
      split_ifs with h3
      · exact ih _ h3 _
      · simp

#print axioms Describability.Hyper.Hs_le_one

/-- In the paper: "hyperarithmetic" (Theorem 14(b), Corollary 15; Sacks, 1990) — the
definition via the hyperarithmetic hierarchy: f is computable from some H(a), a ∈ O. -/
def HYP (f : ℕ → ℕ) : Prop := ∃ a, OK none a ∧ RecIn (Hs a) f

end Describability.Hyper
