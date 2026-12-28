import Describability.Oracle

/-!
# Theorem 14 with an oracle judge, and single behaviours in Baire space

In the paper: Section 5.3, second further direction, continued from `Oracle.lean`.

`HyperarithmeticIn x f` means that the graph of f is Δ¹₁(x), with x as a parameter of the Kleene
normal form. By the relativized Suslin–Kleene theorem these are the functions in HYP(x); that
relativized theorem is *not* formalized here (the unrelativized one is, `Hyper.suslin_kleene`).
For a computable x the notion is the earlier one (`hyperarithmeticIn_computable`).

**Results.** With an x-judge exactly the functions hyperarithmetic in x have a certification format
(`thm14_rel_iff`). Known: Moschovakis (2009), 4A.8 with the relativization principle 3I.2. Hence
every f is certifiable by some judge (`every_function_certifiable`). In Baire space a single
behaviour y whose {y} an x-judge surely refutes is hyperarithmetic in x (`baire_singleton`), but it need not
be computable from x (`baire_gap`).
-/

namespace Describability.Oracle

open Set
open Describability.CantorSpace Describability.Interactive Describability.Normal

/-! ## Theorem 14 relativized -/

/-- Σ¹₁(x) set: Kleene normal form with the oracle x as a parameter,
b ∈ A ⇔ ∃z ∀k B(b, x↾k, z↾k), B computable. -/
def Sigma11In {β : Type*} [Primcodable β] (x : ℕ → ℕ) (A : Set β) : Prop :=
  ∃ B : β → List ℕ → List ℕ → Bool,
    Computable (fun p : β × List ℕ × List ℕ => B p.1 p.2.1 p.2.2) ∧
      ∀ b, b ∈ A ↔ ∃ z : ℕ → ℕ, ∀ k, B b (prefN x k) (prefN z k) = true

/-- f is hyperarithmetic in x: its graph is Δ¹₁(x). -/
def HyperarithmeticIn (x f : ℕ → ℕ) : Prop :=
  Sigma11In x {p : ℕ × ℕ | f p.1 = p.2} ∧ Sigma11In x {p : ℕ × ℕ | f p.1 = p.2}ᶜ

/-- Certification format whose reader Φ may also use the oracle x. -/
def CertFormatRel (x f : ℕ → ℕ) (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)) : Prop :=
  RecFn x (fun p : List ℕ × ℕ => Φ p.1 p.2) ∧ H.Nonempty ∧ ∀ y ∈ H, ∀ n, Outputs Φ y n (f n)

-- Auxiliary lemma for the relativized Theorem 14; no separate counterpart in the paper (formalization tool).
theorem sigma11In_of_S11 {β : Type*} [Primcodable β] {P : β → (ℕ → ℕ) → Prop} (hP : S11 P)
    (x : ℕ → ℕ) : Sigma11In x {b | P b x} := by
  obtain ⟨B, hB, hs⟩ := hP.normal
  exact ⟨B, hB, fun b => hs b x⟩

#print axioms Describability.Oracle.sigma11In_of_S11

/-- Without information in the oracle nothing changes: for a computable x, "hyperarithmetic in x"
is "hyperarithmetic". -/
theorem hyperarithmeticIn_computable {x : ℕ → ℕ} (hx : Computable x) (f : ℕ → ℕ) :
    HyperarithmeticIn x f ↔ Hyperarithmetic f := by
  have key : ∀ A : Set (ℕ × ℕ), Sigma11In x A ↔ Sigma11 A := by
    intro A
    constructor
    · rintro ⟨B, hB, hA⟩
      have hpre : Computable fun τ : List ℕ => prefN x τ.length := by
        have h1 : Computable fun k : ℕ => prefN x k := by
          refine (Computable.nat_rec (f := fun k : ℕ => k) (g := fun _ => ([] : List ℕ))
            (h := fun (_ : ℕ) (p : ℕ × List ℕ) => p.2 ++ [x p.1]) Computable.id
            (Computable.const []) ?_).of_eq fun k => ?_
          · exact Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd)
              (hx.comp (Computable.fst.comp Computable.snd))
          · induction k with
            | zero => simp [prefN]
            | succ k ih => rw [prefN_succ, ← ih]
        exact h1.comp Computable.list_length
      refine ⟨fun b τ => B b (prefN x τ.length) τ, hB.comp (Computable.pair Computable.fst
        (Computable.pair (hpre.comp Computable.snd) Computable.snd)), fun b => ?_⟩
      simp only [length_prefN]
      exact hA b
    · rintro ⟨B, hB, hA⟩
      exact ⟨fun b _ τ => B b τ, hB.comp Computable.fst (Computable.snd.comp Computable.snd), hA⟩
  exact and_congr (key _) (key _)

#print axioms Describability.Oracle.hyperarithmeticIn_computable

/-- What is computable from x is hyperarithmetic in x. -/
theorem hyperarithmeticIn_of_recFn {x f : ℕ → ℕ} (hf : RecFn x f) : HyperarithmeticIn x f := by
  obtain ⟨D, hD, hs⟩ := hf
  have hOp : Op fun (p : ℕ × ℕ) (h : ℕ → ℕ) => ∃ L, D p.1 p.2 (prefN h L) = true :=
    ⟨fun _ t => t, fun c _ σ => D c.1 c.2 σ, Computable.snd,
      hD.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair
        (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))),
      fun _ _ => Iff.rfl⟩
  constructor
  · convert sigma11In_of_S11 (S11.of_op hOp) x using 1
    ext p
    exact hs p.1 p.2
  · convert sigma11In_of_S11 (Hyper.Op.not_S11 hOp) x using 1
    ext p
    exact not_congr (hs p.1 p.2)

#print axioms Describability.Oracle.hyperarithmeticIn_of_recFn

-- Auxiliary lemma for the relativized Theorem 14; no separate counterpart in the paper (formalization tool).
/-- An x-computable question about y↾p, with y and x read from one function h. -/
theorem op_two {γ : Type*} [Primcodable γ] {E : γ → List ℕ → List ℕ → Bool}
    (hE : Computable fun p : γ × List ℕ × List ℕ => E p.1 p.2.1 p.2.2) {p : γ → ℕ}
    (hp : Computable p) :
    Op fun c h => ∃ L, E c (prefN (fun i => h (Nat.pair 0 i)) (p c))
      (prefN (fun i => h (Nat.pair 1 i)) L) = true := by
  have hr : ∀ a : ℕ, Primrec₂ fun (_ : Unit) (i : ℕ) => Nat.pair a i := fun a =>
    Primrec₂.natPair.comp (Primrec.const a) Primrec.snd
  have hext : ∀ a : ℕ, Computable fun q : ℕ × List ℕ => ext (Nat.pair a) q.1 q.2 := fun a =>
    (primrec_ext (hr a)).to_comp.comp (Computable.pair (Computable.const ()) Computable.id)
  have hbnd : ∀ a : ℕ, Computable fun L : ℕ => bnd (Nat.pair a) L := fun a =>
    (primrec_bnd (hr a)).to_comp.comp (Computable.const ()) Computable.id
  have hE' : Computable₂ fun (q : γ × ℕ) (σ : List ℕ) =>
      E q.1 (ext (Nat.pair 0) (p q.1) σ) (ext (Nat.pair 1) q.2 σ) :=
    hE.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair
      ((hext 0).comp (Computable.pair (hp.comp (Computable.fst.comp Computable.fst))
        Computable.snd))
      ((hext 1).comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))))
  have hlen : Computable fun q : γ × ℕ => max (bnd (Nat.pair 0) (p q.1)) (bnd (Nat.pair 1) q.2) :=
    Primrec.nat_max.to_comp.comp ((hbnd 0).comp (hp.comp Computable.fst))
      ((hbnd 1).comp Computable.snd)
  refine (Op.atom hE' hlen).exists.of_iff fun c h => exists_congr fun L => ?_
  dsimp only
  rw [ext_prefN h (Nat.pair 0) fun i hi => lt_of_lt_of_le (lt_bnd _ hi) (le_max_left _ _),
    ext_prefN h (Nat.pair 1) fun i hi => lt_of_lt_of_le (lt_bnd _ hi) (le_max_right _ _)]

#print axioms Describability.Oracle.op_two

/-- "y ∈ H and Φ^y(n) = v" for c = (n, v), with y and x read from one function h; DM and DΦ are the
programs of the judge and of the reader. -/
def fmtG (DM : List ℕ → Bool → List ℕ → Bool) (DΦ : List ℕ × ℕ → Option ℕ → List ℕ → Bool)
    (c : ℕ × ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ k, ∃ L, DM (prefN (fun i => h (Nat.pair 0 i)) k) false
      (prefN (fun i => h (Nat.pair 1 i)) L) = true) ∧
    ∃ K, (∃ L, DΦ (prefN (fun i => h (Nat.pair 0 i)) K, c.1) (some c.2)
        (prefN (fun i => h (Nat.pair 1 i)) L) = true) ∧
      ∀ K', K ≤ K' ∨ ∃ L, DΦ (prefN (fun i => h (Nat.pair 0 i)) K', c.1) none
        (prefN (fun i => h (Nat.pair 1 i)) L) = true

-- Auxiliary lemma for the relativized Theorem 14; no separate counterpart in the paper (formalization tool).
theorem S11_fmtG {DM : List ℕ → Bool → List ℕ → Bool}
    {DΦ : List ℕ × ℕ → Option ℕ → List ℕ → Bool}
    (hDM : Computable fun p : List ℕ × Bool × List ℕ => DM p.1 p.2.1 p.2.2)
    (hDΦ : Computable fun p : (List ℕ × ℕ) × Option ℕ × List ℕ => DΦ p.1 p.2.1 p.2.2) :
    S11 (fmtG DM DΦ) := by
  -- the three x-computable questions
  have o1 : Op fun (q : (ℕ × ℕ) × ℕ) (h : ℕ → ℕ) =>
      ∃ L, DM (prefN (fun i => h (Nat.pair 0 i)) q.2) false
        (prefN (fun i => h (Nat.pair 1 i)) L) = true := by
    have e : Computable fun p : ((ℕ × ℕ) × ℕ) × List ℕ × List ℕ =>
        ((p.2.1, false, p.2.2) : List ℕ × Bool × List ℕ) :=
      Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.pair (Computable.const false) (Computable.snd.comp Computable.snd))
    exact op_two (γ := (ℕ × ℕ) × ℕ) (E := fun _ σ τ => DM σ false τ) (p := fun q => q.2)
      ((hDM.comp e).of_eq fun _ => rfl) Computable.snd
  have o2 : Op fun (q : (ℕ × ℕ) × ℕ) (h : ℕ → ℕ) =>
      ∃ L, DΦ (prefN (fun i => h (Nat.pair 0 i)) q.2, q.1.1) (some q.1.2)
        (prefN (fun i => h (Nat.pair 1 i)) L) = true := by
    have e : Computable fun p : ((ℕ × ℕ) × ℕ) × List ℕ × List ℕ =>
        (((p.2.1, p.1.1.1), some p.1.1.2, p.2.2) : (List ℕ × ℕ) × Option ℕ × List ℕ) :=
      Computable.pair (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (Computable.pair (Computable.option_some.comp (Computable.snd.comp
          (Computable.fst.comp Computable.fst))) (Computable.snd.comp Computable.snd))
    exact op_two (γ := (ℕ × ℕ) × ℕ) (E := fun q σ τ => DΦ (σ, q.1.1) (some q.1.2) τ)
      (p := fun q => q.2) ((hDΦ.comp e).of_eq fun _ => rfl) Computable.snd
  have o3 : Op fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (h : ℕ → ℕ) =>
      ∃ L, DΦ (prefN (fun i => h (Nat.pair 0 i)) r.2, r.1.1.1) none
        (prefN (fun i => h (Nat.pair 1 i)) L) = true := by
    have e : Computable fun p : (((ℕ × ℕ) × ℕ) × ℕ) × List ℕ × List ℕ =>
        (((p.2.1, p.1.1.1.1), none, p.2.2) : (List ℕ × ℕ) × Option ℕ × List ℕ) :=
      Computable.pair (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
        (Computable.pair (Computable.const none) (Computable.snd.comp Computable.snd))
    exact op_two (γ := ((ℕ × ℕ) × ℕ) × ℕ) (E := fun r σ τ => DΦ (σ, r.1.1.1) none τ)
      (p := fun r => r.2) ((hDΦ.comp e).of_eq fun _ => rfl) Computable.snd
  have o4 : S11 fun (r : ((ℕ × ℕ) × ℕ) × ℕ) (_ : ℕ → ℕ) => r.1.2 ≤ r.2 :=
    (Hyper.dl_prop (γ := ((ℕ × ℕ) × ℕ) × ℕ) (p := fun q => q.1.2 ≤ q.2)
      (Primrec.nat_le.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp).1
  exact S11.and (S11.forall (S11.of_op o1))
    (S11.exists (S11.and (S11.of_op o2) (S11.forall (o4.or (S11.of_op o3)))))

#print axioms Describability.Oracle.S11_fmtG

/-- In the paper: Theorem 14(b) relativized: if f has a certification format in which H is surely
refutable by an x-judge (and the reader may use x too), then f is hyperarithmetic in x. -/
theorem hyperarithmeticIn_of_format {x f : ℕ → ℕ} {Φ : List ℕ → ℕ → Option ℕ}
    {H : Set (ℕ → ℕ)} (hF : CertFormatRel x f Φ H) (hH : EffSurelyRefutableRel x H) :
    HyperarithmeticIn x f := by
  obtain ⟨⟨DΦ, hDΦ, hΦ⟩, ⟨y₀, hy₀⟩, hv⟩ := hF
  obtain ⟨M, ⟨DM, hDM, hM⟩, hs⟩ := hH
  let G : ℕ × ℕ → (ℕ → ℕ) → Prop := fmtG DM DΦ
  have hG : S11 G := S11_fmtG hDM hDΦ
  -- the meaning of G at h = (y, x)
  let env : (ℕ → ℕ) → ℕ → ℕ := fun h k => h k.unpair.2
  have hGs : ∀ (c : ℕ × ℕ) (y : ℕ → ℕ), G c (fcons y (env x)) ↔ y ∈ H ∧ Outputs Φ y c.1 c.2 := by
    intro c y
    have eY : (fun i => fcons y (env x) (Nat.pair 0 i)) = y := by funext i; simp [fcons]
    have eX : (fun i => fcons y (env x) (Nat.pair 1 i)) = x := by funext i; simp [fcons, env]
    simp only [G, fmtG, eY, eX, ← hM, ← hΦ]
    refine and_congr ?_ (exists_congr fun K => and_congr_right fun _ => forall_congr' fun K' => ?_)
    · rw [← not_iff_not, hs]
      push Not
      simp
    · rw [← not_lt, ← imp_iff_not_or]
  -- quantify y away; the oracle remains as the parameter
  have hproj : ∀ {Q : ℕ × ℕ → (ℕ → ℕ) → Prop}, S11 Q →
      Sigma11In x {c | ∃ y, Q c (fcons y (env x))} := fun hQ =>
    sigma11In_of_S11 (hQ.existsF.reindex (r := fun _ k => k.unpair.2)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) x
  constructor
  · convert hproj hG using 1
    ext c
    simp only [mem_ofPred_eq, hGs]
    constructor
    · intro h
      exact ⟨y₀, hy₀, h ▸ hv y₀ hy₀ c.1⟩
    · rintro ⟨y, hy, h⟩
      exact Outputs.unique (hv y hy c.1) h
  · have hG' : S11 fun (c : ℕ × ℕ) h => ∃ v, v ≠ c.2 ∧ G (c.1, v) h := by
      refine S11.exists (Q := fun (q : (ℕ × ℕ) × ℕ) h => q.2 ≠ q.1.2 ∧ G (q.1.1, q.2) h)
        (S11.and ?_ (hG.comp (Computable.pair (Computable.fst.comp Computable.fst)
          Computable.snd)))
      exact (Hyper.dl_prop (γ := (ℕ × ℕ) × ℕ) (p := fun q => q.2 ≠ q.1.2)
        ((Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd
          (Primrec.snd.comp Primrec.fst))).to_comp.of_eq fun q => by simp)).1
    convert hproj hG' using 1
    ext c
    simp only [mem_compl_iff, mem_ofPred_eq, hGs]
    constructor
    · intro h
      exact ⟨y₀, f c.1, h, hy₀, hv y₀ hy₀ c.1⟩
    · rintro ⟨y, v, hne, hy, h⟩ he
      exact hne (he ▸ Outputs.unique h (hv y hy c.1))

#print axioms Describability.Oracle.hyperarithmeticIn_of_format

/-- One cell of the refuting method of the converse of Theorem 14, with the oracle segment as an
argument: a = ((l, σ), n), k is the length of the witness segment. -/
def cellR (B : ℕ × ℕ → List ℕ → List ℕ → Bool) (a : (List ℕ × List ℕ) × ℕ) (k : ℕ) : Bool :=
  !decide (Nat.pair a.2 k < a.1.1.length) ||
    B (a.2, a.1.1.getD (Nat.pair a.2 0) 0) (a.1.2.take (witL a.1.1 a.2 k).length)
      (witL a.1.1 a.2 k)

-- Auxiliary lemma for the relativized Theorem 14; no separate counterpart in the paper (formalization tool).
theorem computable_cellR {B : ℕ × ℕ → List ℕ → List ℕ → Bool}
    (hB : Computable fun p : (ℕ × ℕ) × List ℕ × List ℕ => B p.1 p.2.1 p.2.2) :
    Computable₂ (cellR B) := by
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have hl : Primrec fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hw : Primrec fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => witL p.1.1.1 p.1.2 p.2 :=
    primrec_witL.comp (Primrec.pair (Primrec.pair hl hn) Primrec.snd)
  have h1 : Primrec fun p : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      !decide (Nat.pair p.1.2 p.2 < p.1.1.1.length) :=
    Primrec.not.comp (Primrec.nat_lt.decide.comp (Primrec₂.natPair.comp hn Primrec.snd)
      (Primrec.list_length.comp hl))
  have h2 : Primrec fun p : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      (p.1.2, p.1.1.1.getD (Nat.pair p.1.2 0) 0) :=
    Primrec.pair hn ((Primrec.list_getD 0).comp hl (Primrec₂.natPair.comp hn (Primrec.const 0)))
  have h3 : Primrec fun p : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      p.1.1.2.take (witL p.1.1.1 p.1.2 p.2).length :=
    Primrec.list_take.comp (Primrec.list_length.comp hw)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have h4 : Computable fun p : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      B (p.1.2, p.1.1.1.getD (Nat.pair p.1.2 0) 0)
        (p.1.1.2.take (witL p.1.1.1 p.1.2 p.2).length) (witL p.1.1.1 p.1.2 p.2) :=
    hB.comp (Computable.pair h2.to_comp (Computable.pair h3.to_comp hw.to_comp))
  exact hor.comp h1.to_comp h4

#print axioms Describability.Oracle.computable_cellR

-- Auxiliary lemma for the relativized Theorem 14; no separate counterpart in the paper (formalization tool).
/-- The refuting method of the converse of Theorem 14, with the oracle segment as an argument. -/
theorem computable_MConv_rel {B : ℕ × ℕ → List ℕ → List ℕ → Bool}
    (hB : Computable fun p : (ℕ × ℕ) × List ℕ × List ℕ => B p.1 p.2.1 p.2.2) :
    Computable fun q : List ℕ × List ℕ => MConv (fun p τ => B p (q.2.take τ.length) τ) q.1 := by
  have r1 : Computable fun a : (List ℕ × List ℕ) × ℕ => List.range a.1.1.length :=
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have r2 : Computable fun a : List ℕ × List ℕ => List.range a.1.length :=
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)).to_comp
  have h : Computable fun a : List ℕ × List ℕ => !((List.range a.1.length).all fun n =>
      (List.range a.1.length).all fun k => cellR B (a, n) k) :=
    Primrec.not.to_comp.comp (computable_list_all r2 (computable_list_all r1 (computable_cellR hB)))
  exact h.of_eq fun a => rfl

#print axioms Describability.Oracle.computable_MConv_rel

/-- In the paper: the converse of Theorem 14(b) relativized: every function hyperarithmetic in x
has a certification format with a computable reader in which H is surely refutable by an
x-judge. -/
theorem format_of_hyperarithmeticIn {x f : ℕ → ℕ} (hf : HyperarithmeticIn x f) :
    ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffSurelyRefutableRel x H := by
  obtain ⟨⟨B, hB, hBA⟩, -⟩ := hf
  -- the matrix with the oracle filled in
  let B' : ℕ × ℕ → List ℕ → Bool := fun p τ => B p (prefN x τ.length) τ
  have hBA' : ∀ p : ℕ × ℕ, f p.1 = p.2 ↔ ∃ z : ℕ → ℕ, ∀ k, B' p (prefN z k) = true := fun p => by
    simpa [B'] using hBA p
  have hw : ∀ n, ∃ z : ℕ → ℕ, ∀ k, B' (n, f n) (prefN z k) = true := fun n =>
    (hBA' (n, f n)).1 rfl
  choose z hz using hw
  let y₀ : ℕ → ℕ := fun p => if p.unpair.2 = 0 then f p.unpair.1 else z p.unpair.1 (p.unpair.2 - 1)
  have hy₀ : y₀ ∈ HConv B' := by
    intro n k
    have e1 : cvVal y₀ n = f n := by simp [cvVal, y₀]
    have e2 : cvWit y₀ n = z n := by funext j; simp [cvWit, y₀]
    rw [e1, e2]
    exact hz n k
  have hval : ∀ y ∈ HConv B', ∀ n, cvVal y n = f n := fun y hy n =>
    ((hBA' (n, cvVal y n)).2 ⟨cvWit y n, hy n⟩).symm
  refine ⟨ΦConv, HConv B', ⟨computable_ΦConv, ⟨y₀, hy₀⟩, fun y hy n => ?_⟩, MConv B', ?_,
    fun y => ?_⟩
  · refine ⟨Nat.pair n 0 + 1, ?_, fun L' hL' => ?_⟩
    · simp [ΦConv_prefN, hval y hy n]
    · have : ¬ Nat.pair n 0 < L' := by omega
      simp [ΦConv_prefN, this]
  · -- the method needs x only up to the length of the observed segment
    have hfin : ∀ (l : List ℕ) L, l.length ≤ L →
        MConv (fun p τ => B p ((prefN x L).take τ.length) τ) l = MConv B' l := by
      intro l L hL
      have hcell : ∀ n, ∀ k ∈ List.range l.length,
          B (n, l.getD (Nat.pair n 0) 0) ((prefN x L).take (witL l n k).length) (witL l n k) =
            B (n, l.getD (Nat.pair n 0) 0) (prefN x (witL l n k).length) (witL l n k) := by
        intro n k hk
        have hkl : k < l.length := by simpa using hk
        have e : (witL l n k).length = k := by simp [witL]
        rw [e, take_prefN x (by omega)]
      simp only [MConv, B']
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      refine forall_congr' fun n => imp_congr_right fun _ => forall_congr' fun k =>
        imp_congr_right fun hk => ?_
      rw [hcell n k hk]
    refine ⟨fun l b σ => decide (l.length ≤ σ.length) &&
      decide (MConv (fun p τ => B p (σ.take τ.length) τ) l = b), ?_, fun l b => ?_⟩
    · have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
      refine hand.comp (Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).to_comp ?_
      exact Primrec.eq.decide.to_comp.comp ((computable_MConv_rel hB).comp
        (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
        (Computable.fst.comp Computable.snd)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefN]
      constructor
      · intro h
        exact ⟨l.length, le_rfl, by rw [hfin l _ le_rfl, h]⟩
      · rintro ⟨L, hL, h⟩
        rw [← hfin l L hL, h]
  · simp only [HConv, mem_ofPred_eq, not_forall, Bool.not_eq_true, MConv_prefN]
    constructor
    · rintro ⟨n, k, h⟩
      exact ⟨Nat.pair n k + 1, n, k, Nat.lt_succ_self _, h⟩
    · rintro ⟨_, n, k, -, h⟩
      exact ⟨n, k, h⟩

#print axioms Describability.Oracle.format_of_hyperarithmeticIn

/-- In the paper: Theorem 14 relativized, full characterization: with a judge that uses the oracle
x (surely refuting H or verifying it in the limit), exactly the functions hyperarithmetic in x
have a certification format. The upper bound moves from the hyperarithmetic functions to those
hyperarithmetic in x. (Known: Moschovakis 2009, 4A.8 with the relativization principle 3I.2;
Kihara, Marcone & Pauly 2020, Corollary 3.4, for the upper bound.) -/
theorem thm14_rel_iff {x f : ℕ → ℕ} :
    HyperarithmeticIn x f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormatRel x f Φ H ∧ (EffSurelyRefutableRel x H ∨ EffLimitVerifiableRel x H) := by
  constructor
  · intro hf
    obtain ⟨Φ, H, ⟨hΦ, hne, hv⟩, hH⟩ := format_of_hyperarithmeticIn hf
    exact ⟨Φ, H, ⟨RecFn.of_computable x hΦ, hne, hv⟩, Or.inl hH⟩
  · rintro ⟨Φ, H, ⟨hΦ, hne, hv⟩, hH | hH⟩
    · exact hyperarithmeticIn_of_format ⟨hΦ, hne, hv⟩ hH
    · obtain ⟨H', hsub, hne', hH'⟩ := exists_refutable_subset hH hne
      exact hyperarithmeticIn_of_format ⟨hΦ, hne', fun y hy => hv y (hsub hy)⟩ hH'

#print axioms Describability.Oracle.thm14_rel_iff

/-- In the paper: Section 5.3, consequence for the debate: every function f, however far from the
machines, has a certification format for a suitable judge (one with the oracle f). -/
theorem every_function_certifiable (f : ℕ → ℕ) :
    ∃ (x : ℕ → ℕ) (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffSurelyRefutableRel x H :=
  ⟨f, format_of_hyperarithmeticIn (hyperarithmeticIn_of_recFn (Hyper.recIn_self f))⟩

#print axioms Describability.Oracle.every_function_certifiable

/-- In the paper: Corollary 15 does not survive an oracle: some function (in the proof: the
characteristic function of Kleene's O) has no format for a computable judge, but it has one for a
suitable oracle judge. The version that names O is `oracle_goes_beyond_chiO`. -/
theorem oracle_goes_beyond : ∃ f : ℕ → ℕ,
    (¬ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ (EffSurelyRefutableN H ∨ EffLimitVerifiableN H)) ∧
    ∃ (x : ℕ → ℕ) (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffSurelyRefutableRel x H :=
  ⟨chiO, thm14b_special (α := ℕ) chiO_not_hyperarithmetic, every_function_certifiable chiO⟩

#print axioms Describability.Oracle.oracle_goes_beyond

/-! ## Single behaviours in Baire space -/

/-- In the paper: Section 5.3, Baire space, upper bound: if an x-judge surely refutes {y} for
y ∈ ℕ^ℕ, then y is hyperarithmetic in x (known: Moschovakis 2009, 3E.16). -/
theorem baire_singleton {x y : ℕ → ℕ} (h : EffSurelyRefutableRel x ({y} : Set (ℕ → ℕ))) :
    HyperarithmeticIn x y := by
  let Φ : List ℕ → ℕ → Option ℕ := fun l n => l[n]?
  refine hyperarithmeticIn_of_format (Φ := Φ) ⟨RecFn.of_computable x
    (Primrec.list_getElem?.to_comp.comp Computable.fst Computable.snd), singleton_nonempty y, ?_⟩ h
  rintro z rfl n
  refine ⟨n + 1, ?_, fun L' hL' => ?_⟩
  · simp only [Φ, Interactive.getElem?_prefN]
    simp
  · simp only [Φ, Interactive.getElem?_prefN]
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
    omega

#print axioms Describability.Oracle.baire_singleton

/-- In the paper: Section 5.3, Baire space, the gap: the equivalence of `singleton_refutable_iff`
fails there. The behaviour y* of Proposition 13 (truth in arithmetic with least witnesses) is
singled out by a computable judge, so {y*} is testable relative to a computable oracle, yet y* is
not computable. The answers here are pairs in Bool × ℕ; for ℕ^ℕ see `baire_gap_nat`. -/
theorem baire_gap : ∃ y : ℕ → Bool × ℕ,
    (∀ x, EffSurelyRefutableRel x ({y} : Set (ℕ → Bool × ℕ))) ∧ ¬ Computable y :=
  ⟨yNStar, fun x => refutableRel_of_eff x (prop13_singleton ▸ prop13_refutable),
    prop13_excludes yNStar yNStar_mem⟩

#print axioms Describability.Oracle.baire_gap

end Describability.Oracle
