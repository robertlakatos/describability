import Describability.Hyp1

/-!
# Theorem 14: the full characterization (converse of part (b))

In the paper: Theorem 14, full characterization. Part (b) says that a function that is not
hyperarithmetic has no certification format (Φ, H) in which H is effectively surely refutable
(`thm14b_special`). Here the converse is formalized: **every hyperarithmetic function has a
certification format in which H is effectively surely refutable** (`thm14_converse`), so the two
together give the characterization (`thm14_iff`). The characterization is a known result: Monin &
Patey (2019); Kihara, Marcone & Pauly (2020), Corollary 3.3 (the member of a Π⁰₁ singleton is
hyperarithmetic). See "Provenance of the results" in the README.

**Proof.** Since f is hyperarithmetic, its graph is Σ¹₁ (in Kleene normal form):
f(n) = m ⇔ ∃z ∈ ℕ^ℕ ∀k B((n, m), z↾k), with B computable. A behaviour y ∈ ℕ^ℕ carries in
y(⟨n, 0⟩) a value for n and in y(⟨n, k+1⟩) = zₙ(k) a witness for it. Let
H = {y | ∀n ∀k B((n, y(⟨n, 0⟩)), zₙ↾k)}.
* H is a Π⁰₁ class: a violation (n, k) becomes visible on the segment y↾(⟨n, k⟩ + 1), so the
  method "say no when a violation is visible" refutes it effectively.
* H is nonempty: the true values f(n) with witnesses chosen for them.
* For y ∈ H the value y(⟨n, 0⟩) has a witness, so it equals f(n); Φ reads it off.

Only the Σ¹₁ half of the hyperarithmeticity of f is used. The route through the hyperarithmetic
hierarchy (Suslin–Kleene, f ≤_T H(a), a Π⁰₁ singleton coding the H(u), u ≤_O a) is not needed;
see the report.
-/

namespace Describability

open Describability.CantorSpace (computable_list_all)

/-! ## Coding values and witnesses in one behaviour -/

/-- The value claimed for n: y(⟨n, 0⟩). -/
def cvVal (y : ℕ → ℕ) (n : ℕ) : ℕ := y (Nat.pair n 0)

/-- The witness for n: zₙ(k) = y(⟨n, k + 1⟩). -/
def cvWit (y : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := fun k => y (Nat.pair n (k + 1))

/-- The hypothesis of the format: every claimed value has a witness, checked on every finite
segment of the witness (B is the matrix of the Σ¹₁ normal form of the graph). -/
def HConv (B : ℕ × ℕ → List ℕ → Bool) : Set (ℕ → ℕ) :=
  {y | ∀ n k, B (n, cvVal y n) (prefN (cvWit y n) k) = true}

/-- The functional of the format: Φ^y(n) = y(⟨n, 0⟩), as soon as this position is seen. -/
def ΦConv (l : List ℕ) (n : ℕ) : Option ℕ :=
  bif decide (Nat.pair n 0 < l.length) then some (l.getD (Nat.pair n 0) 0) else none

/-- The first k witness entries for n, read from a finite segment. -/
def witL (l : List ℕ) (n k : ℕ) : List ℕ :=
  (List.range k).map fun j => l.getD (Nat.pair n (j + 1)) 0

/-- The refuting method: "no" if some n, k with ⟨n, k⟩ inside the segment violate the matrix. -/
def MConv (B : ℕ × ℕ → List ℕ → Bool) (l : List ℕ) : Bool :=
  !((List.range l.length).all fun n => (List.range l.length).all fun k =>
    !decide (Nat.pair n k < l.length) || B (n, l.getD (Nat.pair n 0) 0) (witL l n k))

/-! ## Reading off finite segments -/

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem getD_prefN_conv (y : ℕ → ℕ) {i L : ℕ} (h : i < L) : (prefN y L).getD i 0 = y i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp [prefN]

#print axioms Describability.getD_prefN_conv

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem pair_le_pair_right (n : ℕ) {j k : ℕ} (h : j ≤ k) : Nat.pair n j ≤ Nat.pair n k := by
  rcases h.lt_or_eq with h | rfl
  · exact (Nat.pair_lt_pair_right n h).le
  · exact le_rfl

#print axioms Describability.pair_le_pair_right

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem witL_prefN (y : ℕ → ℕ) {n k L : ℕ} (h : Nat.pair n k < L) :
    witL (prefN y L) n k = prefN (cvWit y n) k := by
  apply List.ext_getElem (by simp [witL])
  intro j h1 h2
  have hj : j < k := by simpa using h2
  have hle : Nat.pair n (j + 1) < L := lt_of_le_of_lt (pair_le_pair_right n hj) h
  simp [witL, prefN, cvWit, hle]

#print axioms Describability.witL_prefN

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem ΦConv_prefN (y : ℕ → ℕ) (L n : ℕ) :
    ΦConv (prefN y L) n = if Nat.pair n 0 < L then some (cvVal y n) else none := by
  by_cases h : Nat.pair n 0 < L
  · simp [ΦConv, h, cvVal, prefN]
  · simp [ΦConv, h]

#print axioms Describability.ΦConv_prefN

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
/-- The method says "no" on y↾L exactly when a violation (n, k) with ⟨n, k⟩ < L is visible. -/
theorem MConv_prefN (B : ℕ × ℕ → List ℕ → Bool) (y : ℕ → ℕ) (L : ℕ) :
    MConv B (prefN y L) = true ↔
      ∃ n k, Nat.pair n k < L ∧ B (n, cvVal y n) (prefN (cvWit y n) k) = false := by
  simp only [MConv, length_prefN, Bool.not_eq_true', List.all_eq_false, List.mem_range,
    List.all_eq_true, not_forall, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq, exists_prop]
  constructor
  · rintro ⟨n, -, k, -, hk, hB⟩
    have h0 : Nat.pair n 0 < L := lt_of_le_of_lt (pair_le_pair_right n (Nat.zero_le k)) hk
    rw [getD_prefN_conv y h0, witL_prefN y hk] at hB
    exact ⟨n, k, hk, hB⟩
  · rintro ⟨n, k, hk, hB⟩
    have h0 : Nat.pair n 0 < L := lt_of_le_of_lt (pair_le_pair_right n (Nat.zero_le k)) hk
    refine ⟨n, lt_of_le_of_lt (Nat.left_le_pair n k) hk, k,
      lt_of_le_of_lt (Nat.right_le_pair n k) hk, hk, ?_⟩
    rw [getD_prefN_conv y h0, witL_prefN y hk]
    exact hB

#print axioms Describability.MConv_prefN

/-! ## Computability -/

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem primrec_witL : Primrec fun p : (List ℕ × ℕ) × ℕ => witL p.1.1 p.1.2 p.2 := by
  have hg : Primrec₂ fun (p : (List ℕ × ℕ) × ℕ) (j : ℕ) => p.1.1.getD (Nat.pair p.1.2 (j + 1)) 0 :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.succ.comp Primrec.snd))
  exact Primrec.list_map (Primrec.list_range.comp Primrec.snd) hg

#print axioms Describability.primrec_witL

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem computable_ΦConv : Computable₂ ΦConv := by
  have hp : Primrec fun p : List ℕ × ℕ => Nat.pair p.2 0 :=
    Primrec₂.natPair.comp Primrec.snd (Primrec.const 0)
  exact (Primrec.cond (Primrec.nat_lt.decide.comp hp (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp ((Primrec.list_getD 0).comp Primrec.fst hp))
    (Primrec.const none)).to_comp

#print axioms Describability.computable_ΦConv

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
theorem computable_MConv {B : ℕ × ℕ → List ℕ → Bool} (hB : Computable₂ B) :
    Computable (MConv B) := by
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  -- the innermost test, at ((l, n), k)
  have hq : Computable₂ fun (a : List ℕ × ℕ) (k : ℕ) =>
      !decide (Nat.pair a.2 k < a.1.length) ||
        B (a.2, a.1.getD (Nat.pair a.2 0) 0) (witL a.1 a.2 k) := by
    have h1 : Computable fun p : (List ℕ × ℕ) × ℕ => !decide (Nat.pair p.1.2 p.2 < p.1.1.length) :=
      (Primrec.not.comp (Primrec.nat_lt.decide.comp
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))).to_comp
    have h2 : Computable fun p : (List ℕ × ℕ) × ℕ =>
        B (p.1.2, p.1.1.getD (Nat.pair p.1.2 0) 0) (witL p.1.1 p.1.2 p.2) :=
      hB.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) ((Primrec.list_getD 0).comp
        (Primrec.fst.comp Primrec.fst) (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const 0)))).to_comp primrec_witL.to_comp
    exact hor.comp h1 h2
  have hinner : Computable₂ fun (l : List ℕ) (n : ℕ) => (List.range l.length).all fun k =>
      !decide (Nat.pair n k < l.length) || B (n, l.getD (Nat.pair n 0) 0) (witL l n k) :=
    computable_list_all (f := fun a : List ℕ × ℕ => List.range a.1.length)
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)).to_comp hq
  have hall := computable_list_all (f := fun l : List ℕ => List.range l.length)
    (Primrec.list_range.comp Primrec.list_length).to_comp hinner
  exact (Primrec.not.to_comp.comp hall :)

#print axioms Describability.computable_MConv

/-! ## The format -/

-- Auxiliary lemma for the converse of Theorem 14(b); no separate counterpart in the paper (formalization tool).
/-- The hypothesis is effectively surely refutable (a Π⁰₁ class). -/
theorem refutable_HConv {B : ℕ × ℕ → List ℕ → Bool} (hB : Computable₂ B) :
    EffSurelyRefutableN (HConv B) := by
  refine ⟨MConv B, computable_MConv hB, fun y => ?_⟩
  simp only [HConv, Set.mem_ofPred_eq, not_forall, Bool.not_eq_true, MConv_prefN]
  constructor
  · rintro ⟨n, k, hB⟩
    exact ⟨Nat.pair n k + 1, n, k, Nat.lt_succ_self _, hB⟩
  · rintro ⟨_, n, k, -, hB⟩
    exact ⟨n, k, hB⟩

#print axioms Describability.refutable_HConv

/-- In the paper: Theorem 14, full characterization, converse direction of part (b) (a known
result: Monin & Patey 2019; Kihara, Marcone & Pauly 2020, Corollary 3.3): every hyperarithmetic
function has a certification format (Φ, H) on ℕ^ℕ in which H is effectively surely refutable. -/
theorem thm14_converse {f : ℕ → ℕ} (hf : Hyperarithmetic f) :
    ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧ EffSurelyRefutableN H := by
  obtain ⟨⟨B, hB, hBA⟩, -⟩ := hf
  -- a witness for every true pair (n, f n)
  have hw : ∀ n, ∃ z : ℕ → ℕ, ∀ k, B (n, f n) (prefN z k) = true := fun n =>
    (hBA (n, f n)).1 rfl
  choose z hz using hw
  -- the true behaviour: values f(n), witnesses z n
  let y₀ : ℕ → ℕ := fun p => if p.unpair.2 = 0 then f p.unpair.1 else z p.unpair.1 (p.unpair.2 - 1)
  have hy₀ : y₀ ∈ HConv B := by
    intro n k
    have e1 : cvVal y₀ n = f n := by simp [cvVal, y₀]
    have e2 : cvWit y₀ n = z n := by funext j; simp [cvWit, y₀]
    rw [e1, e2]
    exact hz n k
  -- every element of H outputs f
  have hval : ∀ y ∈ HConv B, ∀ n, cvVal y n = f n := fun y hy n =>
    ((hBA (n, cvVal y n)).2 ⟨cvWit y n, hy n⟩).symm
  refine ⟨ΦConv, HConv B, ⟨computable_ΦConv, ⟨y₀, hy₀⟩, fun y hy n => ?_⟩, refutable_HConv hB⟩
  refine ⟨Nat.pair n 0 + 1, ?_, fun L' hL' => ?_⟩
  · simp [ΦConv_prefN, hval y hy n]
  · have : ¬ Nat.pair n 0 < L' := by omega
    simp [ΦConv_prefN, this]

#print axioms Describability.thm14_converse

/-- In the paper: Theorem 14, full characterization (part (b) together with its converse; a known
result, see `thm14_converse`): a function is hyperarithmetic exactly when it has a certification
format (Φ, H) on ℕ^ℕ in which H is effectively surely refutable. -/
theorem thm14_iff {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffSurelyRefutableN H := by
  refine ⟨thm14_converse, fun ⟨Φ, H, hF, hH⟩ => ?_⟩
  by_contra hf
  exact thm14b_special (α := ℕ) hf ⟨Φ, H, hF, Or.inl hH⟩

#print axioms Describability.thm14_iff

end Describability
