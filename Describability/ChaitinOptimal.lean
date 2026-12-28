import Mathlib

/-!
# Theorem 3 for the usual Kolmogorov complexity

The paper measures KC(x) by the length of the shortest program "on a fixed universal machine"
(Kolmogorov, 1965). `Chaitin.thm3_bits` measures it by the binary length of Mathlib's code number,
and nothing there shows that this measure is within a constant of the usual one. Here Theorem 3 is
proved for programs that are bit strings and for every additively optimal machine, that is, for the
usual notion, and such a machine is shown to exist. The data sequences are bit strings as well.
Added in Round 16.
-/

open Nat.Partrec Encodable

namespace Describability.Chaitin

/-- A machine V reads a bit string (the program) and may print a bit string. It is *additively
optimal* if it is partial computable and simulates every partial computable machine with programs
longer by at most a constant. -/
structure Optimal (V : List Bool →. List Bool) : Prop where
  partrec : Partrec V
  simulates : ∀ U : List Bool →. List Bool, Partrec U →
    ∃ c, ∀ p x, x ∈ U p → ∃ q, x ∈ V q ∧ q.length ≤ p.length + c

/-- Kolmogorov complexity relative to the machine V: the length of the shortest program with which V
prints x. -/
noncomputable def KCof (V : List Bool →. List Bool) (x : List Bool) : ℕ :=
  sInf {n | ∃ p : List Bool, p.length = n ∧ x ∈ V p}

/-- Auxiliary lemma: a program that prints x bounds the complexity of x. -/
theorem KCof_le {V : List Bool →. List Bool} {p x : List Bool} (h : x ∈ V p) :
    KCof V x ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, h⟩

#print axioms Describability.Chaitin.KCof_le

/-- The theorems of a formal system of the form "KC(x) > m", for the complexity measured by V: they
can be enumerated by a machine and are true. -/
structure FormalSystemOf (V : List Bool →. List Bool) where
  thm : ℕ → Option (List Bool × ℕ)
  computable : Computable thm
  sound : ∀ k x m, thm k = some (x, m) → m < KCof V x

/-- F proves the statement "KC(x) > m". -/
def FormalSystemOf.Proves {V : List Bool →. List Bool} (F : FormalSystemOf V) (x : List Bool)
    (m : ℕ) : Prop := ∃ k, F.thm k = some (x, m)

/-- The machine that, on a program of length n, searches for the first theorem "KC(x) > m" of F with
m ≥ 2n and prints its x. -/
def searchV {V : List Bool →. List Bool} (F : FormalSystemOf V) (p : List Bool) (k : ℕ) :
    Option (List Bool) :=
  (F.thm k).bind fun q => cond (decide (2 * p.length ≤ q.2)) (some q.1) none

/-- Auxiliary lemma: the search is computable. -/
theorem computable_searchV {V : List Bool →. List Bool} (F : FormalSystemOf V) :
    Computable₂ (searchV F) := by
  have h1 : Computable fun a : (List Bool × ℕ) × (List Bool × ℕ) =>
      decide (2 * a.1.1.length ≤ a.2.2) :=
    (Primrec.nat_le.decide.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)).to_comp
  exact Computable.option_bind (F.computable.comp Computable.snd)
    (Computable.cond h1 (Computable.option_some.comp (Computable.fst.comp Computable.snd))
      (Computable.const none))

#print axioms Describability.Chaitin.computable_searchV

/-- In the paper: Theorem 3, for the usual Kolmogorov complexity: for every additively optimal
machine V and every sound formal system F there is a constant c_F such that F proves "KC(x) > m" for
no bit string x and no m ≥ c_F; in particular F does not prove "KC(x) > c_F".

Label: known; Chaitin (1974). -/
theorem thm3_optimal {V : List Bool →. List Bool} (hV : Optimal V) (F : FormalSystemOf V) :
    ∃ cF : ℕ, ∀ x m, cF ≤ m → ¬ F.Proves x m := by
  obtain ⟨c, hc⟩ := hV.simulates (fun p => Nat.rfindOpt (searchV F p))
    (Partrec.rfindOpt (computable_searchV F))
  refine ⟨2 * c, fun x m hm ⟨k, hk⟩ => ?_⟩
  have hlen : (List.replicate c false).length = c := List.length_replicate
  have hdom : (Nat.rfindOpt (searchV F (List.replicate c false))).Dom := by
    rw [Nat.rfindOpt_dom]
    refine ⟨k, x, ?_⟩
    simp [searchV, hk, hm]
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec hy
  obtain ⟨q, hq, hql⟩ := hc _ y hy
  obtain ⟨⟨y', m'⟩, hthm, hcond⟩ := Option.bind_eq_some_iff.1 hk'
  rw [hlen] at hcond hql
  by_cases h : 2 * c ≤ m'
  · simp only [h, decide_true, Bool.cond_true, Option.some.injEq] at hcond
    subst hcond
    have h1 := F.sound _ _ _ hthm
    have h2 := KCof_le hq
    omega
  · simp [h] at hcond

#print axioms Describability.Chaitin.thm3_optimal

/-- In the paper: Theorem 3, second sentence, for the usual Kolmogorov complexity: F proves of no
observed data sequence ω↾n that more than c_F bits are needed to produce it.

Label: known; Chaitin (1974). -/
theorem thm3_optimal_data {V : List Bool →. List Bool} (hV : Optimal V) (F : FormalSystemOf V) :
    ∃ cF : ℕ, ∀ (ω : ℕ → Bool) (n : ℕ), ¬ F.Proves (List.ofFn fun i : Fin n => ω i) cF := by
  obtain ⟨cF, h⟩ := thm3_optimal hV F
  exact ⟨cF, fun ω n => h _ _ le_rfl⟩

#print axioms Describability.Chaitin.thm3_optimal_data

/-- The machine that reads a program of the form 0…0 1 q, with e zeros, and runs the e-th program on
q. -/
def univ (p : List Bool) : Part (List Bool) :=
  ((Denumerable.ofNat Code (p.idxOf true)).eval (encode (p.drop (p.idxOf true + 1)))).bind
    fun n => (decode n : Option (List Bool))

/-- In the paper: Section 2.5, item 3, and Theorem 3: "a fixed universal machine" exists: `univ` is
additively optimal, so `thm3_optimal` is not vacuous.

Label: known; Kolmogorov (1965). -/
theorem optimal_univ : Optimal univ := by
  constructor
  · have hidx : Computable fun p : List Bool => p.idxOf true :=
      (Primrec.list_idxOf.comp (Primrec.const true) Primrec.id).to_comp
    have hdrop : Computable fun p : List Bool => p.drop (p.idxOf true + 1) :=
      (Primrec.list_drop.comp (Primrec.succ.comp (Primrec.list_idxOf.comp (Primrec.const true)
        Primrec.id)) Primrec.id).to_comp
    exact Partrec.bind (Code.eval_part.comp ((Computable.ofNat Code).comp hidx)
      (Computable.encode.comp hdrop)) (Computable.ofOption (Computable.decode.comp Computable.snd))
  · intro U hU
    obtain ⟨cd, hcd⟩ := Code.exists_code.1 hU
    refine ⟨encode cd + 1, fun p x hx => ⟨List.replicate (encode cd) false ++ true :: p, ?_, ?_⟩⟩
    · have hi : (List.replicate (encode cd) false ++ true :: p).idxOf true = encode cd := by
        rw [List.idxOf_append_of_notMem (by simp)]
        simp
      have hd : (List.replicate (encode cd) false ++ true :: p).drop (encode cd + 1) = p := by
        rw [List.drop_append]
        simp
      have he : encode x ∈ cd.eval (encode p) := by
        rw [hcd]
        simpa using hx
      simp only [univ, hi, hd, Denumerable.ofNat_encode]
      exact Part.mem_bind he (by simp)
    · simp
      omega

#print axioms Describability.Chaitin.optimal_univ

end Describability.Chaitin
