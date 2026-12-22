import Describability.Hyp3
import Describability.Prop12H4
import Describability.Prop12H2

/-!
# The paper's unnumbered remarks and non-emptiness checks

The independent review revealed that some unnumbered statements of the paper that come with a
proof had no Lean counterpart. They are supplied here:

* after row H4 of Proposition 12: "by Theorem 9 the class of complete extensions of PA has the
  cardinality of the continuum" (`H4_card`);
* the counterexample of the remark after Corollary 10: for answers allowing unbounded natural
  numbers, Theorem 9 does not hold (`unbounded_counterexample`);
* after the definition of the certification format: "If f is not computable, H excludes all
  machines" (`certFormat_excludes`);
* the definition of H3 in Proposition 12: "H3 = H1 ∩ H2 = {χ_T}" (`H3_eq_inter`; the Lean
  definition is directly {χ_T});
* the remark after Proposition 12: "H2 and H3 are topologically closed sets …, therefore [a
  non-computable method] would surely refute both" (`H2_closed_refutable`, `H3_closed_refutable`).

Finally, two non-emptiness checks for the definitions of Corollary 15: W and O are non-trivial.
-/

namespace Describability

open Nat.Partrec (Code)

/-! ## H4 has the cardinality of the continuum -/

/-- In the paper: Proposition 12, the sentence after row H4: "since it is nonempty, excludes
all machines and is a Π⁰₁ class, by Theorem 9 the class of complete extensions of PA has the
cardinality of the continuum". More precisely: H4 (the set of behaviours describing the
complete, consistent extensions of PA) has the cardinality of the continuum. -/
theorem H4_card : Cardinal.mk H4 = Cardinal.continuum :=
  CantorSpace.thm9_refutable H4_effSurelyRefutable H4_nonempty H4_excludes

#print axioms Describability.H4_card

/-! ## If f is not computable, the hypothesis of the format excludes all machines -/

-- Auxiliary lemma for the remark on certification formats; no separate counterpart in the paper.
theorem prefN_eq_rec {α : Type*} (y : ℕ → α) (L : ℕ) :
    prefN y L = Nat.rec (motive := fun _ => List α) [] (fun k acc => acc ++ [y k]) L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [prefN_succ, ih]

#print axioms Describability.prefN_eq_rec

-- Auxiliary lemma for the remark on certification formats; no separate counterpart in the paper.
theorem computable_prefN {α : Type*} [Primcodable α] {y : ℕ → α} (hy : Computable y) :
    Computable fun L => prefN y L := by
  have h1 : Computable fun q : ℕ × (ℕ × List α) => q.2.2 := Computable.snd.comp Computable.snd
  have h2 : Computable fun q : ℕ × (ℕ × List α) => y q.2.1 :=
    hy.comp (Computable.fst.comp Computable.snd)
  have h : Computable₂ fun (_ : ℕ) (p : ℕ × List α) => p.2 ++ [y p.1] :=
    Computable.list_concat.comp h1 h2
  exact (Computable.nat_rec Computable.id (Computable.const []) h).of_eq
    fun L => (prefN_eq_rec y L).symm

#print axioms Describability.computable_prefN

/-- In the paper: the remark after the definition of the certification format: "If f is not
computable, H excludes all machines." Proof: if y ∈ H is computable, then f(n) = Φ^y(n) is
computable by searching the initial segments for the first defined value. -/
theorem certFormat_excludes {α : Type*} [Primcodable α] {f : ℕ → ℕ}
    {Φ : List α → ℕ → Option ℕ} {H : Set (ℕ → α)} (hF : CertFormat f Φ H)
    (hf : ¬ Computable f) : ExcludesMachinesN H := by
  intro y hy hyc
  apply hf
  have hg : Computable₂ fun (n L : ℕ) => Φ (prefN y L) n :=
    (hF.1.comp ((computable_prefN hyc).comp Computable.snd) Computable.fst :)
  have hp : Partrec fun n => Nat.rfindOpt fun L => Φ (prefN y L) n := Partrec.rfindOpt hg
  refine hp.of_eq fun n => ?_
  obtain ⟨L, hL, hlt⟩ := hF.2.2 y hy n
  have hmem : f n ∈ Nat.rfindOpt fun L => Φ (prefN y L) n := by
    unfold Nat.rfindOpt
    refine Part.mem_bind_iff.2 ⟨L, Nat.mem_rfind.2 ⟨by simp [hL], fun hm => ?_⟩, by simp [hL]⟩
    simp [hlt _ hm]
  exact Part.eq_some_iff.2 hmem

#print axioms Describability.certFormat_excludes

/-! ## Unbounded answers: Theorem 9 does not hold -/

/-- The "halting time" sequence: the answer to the e-th query is 0 if φₑ(e) does not halt, and
s+1 if it halts exactly at step s (s is the least number of steps for which `evaln` returns a
result). -/
noncomputable def haltTime (e : ℕ) : ℕ :=
  open Classical in
  if h : ∃ s, (Code.evaln s (Denumerable.ofNat Code e) e).isSome = true then Nat.find h + 1 else 0

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem haltTime_eq_succ_iff (e s : ℕ) :
    haltTime e = s + 1 ↔ (Code.evaln s (Denumerable.ofNat Code e) e).isSome = true ∧
      ∀ s' < s, (Code.evaln s' (Denumerable.ofNat Code e) e).isSome = false := by
  unfold haltTime
  split_ifs with h
  · rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]
    simp
  · push Not at h
    simp [h]

#print axioms Describability.haltTime_eq_succ_iff

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem haltTime_eq_zero_iff (e : ℕ) :
    haltTime e = 0 ↔ ∀ s, (Code.evaln s (Denumerable.ofNat Code e) e).isSome = false := by
  unfold haltTime
  split_ifs with h
  · simp only [false_iff]
    intro h'
    obtain ⟨s, hs⟩ := h
    simp [h' s] at hs
  · push Not at h
    simp [h]

#print axioms Describability.haltTime_eq_zero_iff

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem haltTime_ne_zero_iff (e : ℕ) :
    haltTime e ≠ 0 ↔ (Code.eval (Denumerable.ofNat Code e) e).Dom := by
  rw [Ne, haltTime_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨s, hs⟩
    have hs' : (Code.evaln s (Denumerable.ofNat Code e) e).isSome = true :=
    Option.isSome_iff_ne_none.2 (by simpa using hs)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs'
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩
  · intro h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
    exact ⟨k, by simp [Option.mem_def.1 hk]⟩

#print axioms Describability.haltTime_ne_zero_iff

/-- The halting time sequence is not computable (otherwise the halting problem would be
decidable). -/
theorem haltTime_not_computable : ¬ Computable haltTime := by
  intro h
  -- c ↦ ⌜c ∘ const 0⌝: φ(x) = c(0) for every x, so diagonal halting is the halting of c(0)
  have hred : Computable fun c : Code => Encodable.encode (Code.comp c (Code.const 0)) :=
    (Primrec.encode.comp (Code.primrec₂_comp.comp Primrec.id (Primrec.const _))).to_comp
  have hc : ComputablePred fun c : Code => (Code.eval c 0).Dom := by
    refine ComputablePred.computable_iff.2 ⟨fun c => !decide (haltTime
      (Encodable.encode (Code.comp c (Code.const 0))) = 0), ?_, ?_⟩
    · exact (Primrec.not.comp (Primrec.eq.decide.comp Primrec.fst Primrec.snd) :
        Primrec fun p : ℕ × ℕ => !decide (p.1 = p.2)).to_comp.comp
        (Computable.pair (h.comp hred) (Computable.const 0))
    · funext c
      have := haltTime_ne_zero_iff (Encodable.encode (Code.comp c (Code.const 0)))
      rw [Denumerable.ofNat_encode] at this
      have hev : Code.eval (Code.comp c (Code.const 0)) (Encodable.encode (Code.comp c
          (Code.const 0))) = Code.eval c 0 := by
        simp only [Code.eval, Code.eval_const]
        exact Part.bind_some _ _
      rw [hev] at this
      apply propext
      rw [← this]
      simp
  exact ComputablePred.halting_problem 0 hc

#print axioms Describability.haltTime_not_computable

/-- Checking an answer: (e, v) does not contradict the halting time on the observed segment of
length L. For v = 0, φₑ(e) does not halt within L steps; for v = s+1, it halts exactly at
step s. -/
def okAt (e v L : ℕ) : Bool :=
  bif decide (v = 0) then !(Code.evaln L (Denumerable.ofNat Code e) e).isSome
  else (Code.evaln (v - 1) (Denumerable.ofNat Code e) e).isSome &&
    (List.range (v - 1)).all fun s => !(Code.evaln s (Denumerable.ofNat Code e) e).isSome

/-- The refuting method: "yes" (refutation) if some answer in the segment is contradicted. -/
def refHalt (l : List ℕ) : Bool :=
  !(List.range l.length).all fun i => okAt i (l.getD i 0) l.length

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem primrec_okAt : Primrec fun p : (ℕ × ℕ) × ℕ => okAt p.1.1 p.1.2 p.2 := by
  have hc : Primrec fun p : (ℕ × ℕ) × ℕ => Denumerable.ofNat Code p.1.1 :=
    (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst)
  have hev : ∀ {g : (ℕ × ℕ) × ℕ → ℕ}, Primrec g →
      Primrec fun p : (ℕ × ℕ) × ℕ => (Code.evaln (g p) (Denumerable.ofNat Code p.1.1) p.1.1).isSome :=
    fun hg => Primrec.option_isSome.comp
      (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair hg hc) (Primrec.fst.comp Primrec.fst)))
  have hv1 : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 - 1 :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)
  have hall : Primrec fun p : (ℕ × ℕ) × ℕ => (List.range (p.1.2 - 1)).all fun s =>
      !(Code.evaln s (Denumerable.ofNat Code p.1.1) p.1.1).isSome := by
    have hin : Primrec₂ fun (p : (ℕ × ℕ) × ℕ) (s : ℕ) =>
        !(Code.evaln s (Denumerable.ofNat Code p.1.1) p.1.1).isSome := by
      have := @hev (fun q : (ℕ × ℕ) × ℕ => q.2) Primrec.snd
      exact Primrec.not.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd
          ((Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
    exact Primrec.list_all (Primrec.list_range.comp hv1) hin
  exact Primrec.cond (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
    (Primrec.not.comp (hev Primrec.snd)) (Primrec.and.comp (hev hv1) hall)

#print axioms Describability.primrec_okAt

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem primrec_refHalt : Primrec refHalt := by
  have hin : Primrec₂ fun (l : List ℕ) (i : ℕ) => okAt i (l.getD i 0) l.length :=
    primrec_okAt.comp (Primrec.pair (Primrec.pair Primrec.snd
      (Primrec.list_getD 0 |>.comp Primrec.fst Primrec.snd)) (Primrec.list_length.comp Primrec.fst))
  exact Primrec.not.comp (Primrec.list_all (Primrec.list_range.comp Primrec.list_length) hin)

#print axioms Describability.primrec_refHalt

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem okAt_haltTime (e L : ℕ) : okAt e (haltTime e) L = true := by
  rcases h : haltTime e with _ | s
  · simp [okAt, (haltTime_eq_zero_iff e).1 h L]
  · obtain ⟨h1, h2⟩ := (haltTime_eq_succ_iff e s).1 h
    simp only [okAt, Nat.add_one_ne_zero, decide_false, Bool.cond_false, Nat.add_sub_cancel, h1,
      Bool.true_and, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact fun s' hs' => h2 s' hs'

#print axioms Describability.okAt_haltTime

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem eq_haltTime_of_okAt {e v L : ℕ} (hv : v ≠ 0) (h : okAt e v L = true) : v = haltTime e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
  simp only [okAt, Nat.succ_ne_zero, decide_false, Bool.cond_false, Nat.succ_sub_one,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  exact ((haltTime_eq_succ_iff e s).2 h).symm

#print axioms Describability.eq_haltTime_of_okAt

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem okAt_zero_eventually_false {e : ℕ} (he : haltTime e ≠ 0) :
    ∃ L₀, ∀ L ≥ L₀, okAt e 0 L = false := by
  rw [Ne, haltTime_eq_zero_iff] at he
  push Not at he
  obtain ⟨s, hs⟩ := he
  have hs' : (Code.evaln s (Denumerable.ofNat Code e) e).isSome = true :=
    Option.isSome_iff_ne_none.2 (by simpa using hs)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs'
  refine ⟨s, fun L hL => ?_⟩
  have := Code.evaln_mono hL (Option.mem_def.2 hx)
  simp [okAt, Option.mem_def.1 this]

#print axioms Describability.okAt_zero_eventually_false

-- Auxiliary lemma for the remark after Corollary 10; no separate counterpart in the paper.
theorem getD_prefN {α : Type*} (y : ℕ → α) {n i : ℕ} (d : α) (h : i < n) :
    (prefN y n).getD i d = y i := by
  rw [List.getD_eq_getElem _ _ (by simpa [length_prefN] using h), getElem_prefN]

#print axioms Describability.getD_prefN

/-- The singleton hypothesis {haltTime} is effectively surely refutable. -/
theorem haltTime_effSurelyRefutable : EffSurelyRefutableN ({haltTime} : Set (ℕ → ℕ)) := by
  refine ⟨refHalt, primrec_refHalt.to_comp, fun y => ?_⟩
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hne
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ haltTime i := by
      by_contra h; push Not at h; exact hne (funext h)
    have key : ∃ n, i < n ∧ okAt i (y i) n = false := by
      by_cases hy : y i = 0
      · obtain ⟨L₀, hL₀⟩ := okAt_zero_eventually_false (e := i) (by rw [← hy]; exact hi.symm)
        exact ⟨max (i + 1) L₀, by omega, by rw [hy]; exact hL₀ _ (le_max_right _ _)⟩
      · refine ⟨i + 1, by omega, ?_⟩
        by_contra h
        exact hi (eq_haltTime_of_okAt hy (by simpa using h))
    obtain ⟨n, hin, hok⟩ := key
    refine ⟨n, ?_⟩
    simp only [refHalt, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_false, List.mem_range,
      length_prefN]
    exact ⟨i, hin, by rw [getD_prefN y _ hin, hok]; simp⟩
  · rintro ⟨n, hn⟩ rfl
    simp only [refHalt, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_false, List.mem_range,
      length_prefN] at hn
    obtain ⟨i, hin, hok⟩ := hn
    rw [getD_prefN _ _ hin, okAt_haltTime] at hok
    exact hok rfl

#print axioms Describability.haltTime_effSurelyRefutable

/-- In the paper: the remark after Corollary 10 ("the role of the answer format"): for answers
allowing unbounded natural numbers, Theorem 9 does not hold. The hypothesis admitting only the
halting time sequence is nonempty, excludes all machines, is effectively surely refutable, yet
has only one element (not the cardinality of the continuum). -/
theorem unbounded_counterexample :
    ∃ H : Set (ℕ → ℕ), H.Nonempty ∧ ExcludesMachinesN H ∧ EffSurelyRefutableN H ∧
      Cardinal.mk H = 1 := by
  refine ⟨{haltTime}, Set.singleton_nonempty _, ?_, haltTime_effSurelyRefutable, by simp⟩
  rintro y rfl
  exact haltTime_not_computable

#print axioms Describability.unbounded_counterexample

/-! ## Supplements to Proposition 12: H3 = H1 ∩ H2, topological refutability -/

namespace CantorSpace

/-- In the paper: Proposition 12, the definition of H3: "H3 (Π₁ truth): H1 ∩ H2 = {χ_T}". The Lean
definition (`H3`) is directly {χ_T}; this theorem shows that it coincides with H1 ∩ H2, for
arbitrary R. -/
theorem H3_eq_inter (R : ℕ → ℕ → Bool) : H1 R ∩ H2 R = H3 R := by
  classical
  ext ω
  simp only [Set.mem_inter_iff, H1, H2, H3, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    funext n
    by_cases hn : n ∈ Tset R
    · simp [chiT, hn, h2 n hn]
    · have : ω n ≠ true := fun h => hn (h1 n h)
      simp [chiT, hn] at this ⊢
      exact this
  · rintro rfl
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · simpa [chiT] using hn
    · simp [chiT, hn]

#print axioms Describability.CantorSpace.H3_eq_inter

open Classical in
/-- In the paper: the remark after Proposition 12 ("topological and effective testability"), for
H2: H2 is topologically closed, and a (non-computable) method surely refutes it. That it is
neither effectively surely refutable nor verifiable in the limit is stated by
`prop12_H2_arith`. -/
theorem H2_closed_refutable (R : ℕ → ℕ → Bool) : IsClosed (H2 R) ∧ SurelyVerifiable (H2 R)ᶜ := by
  constructor
  · have : H2 R = ⋂ n ∈ Tset R, {ω : Cantor | ω n = true} := by ext ω; simp [H2]
    rw [this]
    exact isClosed_biInter fun n _ => isClosed_eq (continuous_apply n) continuous_const
  · refine ⟨fun σ => decide (∃ n < σ.length, n ∈ Tset R ∧ σ.getD n false = false), fun ω => ?_⟩
    simp only [Set.mem_compl_iff, H2, Set.mem_ofPred_eq, not_forall, decide_eq_true_eq]
    constructor
    · rintro ⟨n, hn, hω⟩
      refine ⟨n + 1, n, by simp [pref], hn, ?_⟩
      rw [getD_pref ω (by omega)]
      simpa using hω
    · rintro ⟨m, n, hnm, hn, h⟩
      have hnm' : n < m := by simpa [pref] using hnm
      rw [getD_pref ω hnm'] at h
      exact ⟨n, hn, by simp [h]⟩

#print axioms Describability.CantorSpace.H2_closed_refutable

open Classical in
/-- In the paper: the remark after Proposition 12, for H3: H3 is topologically closed, and a
(non-computable) method surely refutes it. The effective side is stated by `prop12_H3_arith`. -/
theorem H3_closed_refutable (R : ℕ → ℕ → Bool) : IsClosed (H3 R) ∧ SurelyVerifiable (H3 R)ᶜ := by
  refine ⟨isClosed_singleton, fun σ => decide (σ ≠ pref (chiT R) σ.length), fun ω => ?_⟩
  simp only [H3, Set.mem_compl_iff, Set.mem_singleton_iff, decide_eq_true_eq]
  have hlen : ∀ n, (pref ω n).length = n := fun n => by simp [pref]
  constructor
  · intro hne
    obtain ⟨i, hi⟩ : ∃ i, ω i ≠ chiT R i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    refine ⟨i + 1, fun heq => hi ?_⟩
    rw [hlen] at heq
    have := congrArg (fun l => l.getD i false) heq
    simpa [getD_pref _ (Nat.lt_succ_self i)] using this
  · rintro ⟨n, hn⟩ rfl
    exact hn (by rw [hlen])

#print axioms Describability.CantorSpace.H3_closed_refutable

end CantorSpace

/-! ## Non-emptiness checks for Corollary 15 -/

-- Sanity check: W is nonempty; the constant 0 program (empty relation) is a well-ordering.
/-- ⌜zero⌝ ∈ W. -/
theorem zero_mem_W : Encodable.encode Code.zero ∈ W := by
  have h : ∀ a b, ¬ relOf (Encodable.encode Code.zero) a b := by
    intro a b
    simp only [relOf, Denumerable.ofNat_encode, Code.eval]
    show 1 ∉ Part.some 0
    simp
  refine ⟨fun x => ⟨0, by omega, ?_⟩, fun a b hab => (h a b hab).elim,
    fun a b hab => (h a b hab).elim, fun a b c hab => (h a b hab).elim,
    fun a b ha => (h a a ha).elim, ⟨fun a => ⟨a, fun b hb => (h b a hb.1).elim⟩⟩⟩
  simp only [Denumerable.ofNat_encode, Code.eval]
  exact Part.mem_some 0

#print axioms Describability.zero_mem_W

-- Sanity check: O has elements beyond 1, and <_O is nonempty.
/-- 2 = 2^1 ∈ O and 1 <_O 2. -/
theorem two_mem_O : 2 ∈ KleeneO ∧ OK (some 1) 2 :=
  ⟨(OK.succ OK.one : OK none (2 ^ 1)), (OK.succLt OK.one : OK (some 1) (2 ^ 1))⟩

#print axioms Describability.two_mem_O

end Describability
