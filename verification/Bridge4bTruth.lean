import Bridge4bJudges
import Bridge2Arith

/-!
# The true sentences without witnesses

`TrueSentenceBehaviour E` answers along the enumeration `E` of the specification; the repository's
`chiTA` answers along the codes of its own formulas. The two are translated into each other: the
code of the n-th sentence is computable, and so is an index for the code of a sentence. The enumeration `E`
lists formulas with named variables, so two indices can belong to the same formula of the
repository; a respondent that answers these two differently is refuted by this alone.
-/

open Describability Describability.Formula
open Describability.CantorSpace (Cantor pref)

namespace Bridge4b

variable (E : ArithmeticEnumeration)

/-- The repository's code of the n-th sentence of the enumeration. -/
def truthCode (n : ℕ) : ℕ := enc (Bridge2.un (E.sentence n))

/-- The code of the n-th sentence is computable. -/
theorem computable_truthCode : Computable (truthCode E) := by
  obtain ⟨x, hx, hraw⟩ := Bridge2.exists_raw E.sentenceCode_computable E.sentenceCode_correct
  refine ((primrec_enc.comp Bridge2.primrec_unR).to_comp.comp hx).of_eq fun n => ?_
  simp only [truthCode, Bridge2.unR, hraw]

#print axioms Bridge4b.computable_truthCode

/-- The n-th entry is a sentence. -/
theorem closed_un (n : ℕ) : (Bridge2.un (E.sentence n)).ClosedBelow 0 :=
  (Bridge2.spec_isArithSentence_iff _).1 (E.sentence_is_sentence n)

#print axioms Bridge4b.closed_un

/-- The truth value of the n-th sentence is the value of χ_TA at its code. -/
theorem truth_eq (n : ℕ) : TrueSentenceBehaviour E n = chiTA (truthCode E n) := by
  rw [Bool.eq_iff_iff, truthCode, chiTA_enc (closed_un E n), ← Bridge2.spec_trueInNat_iff]
  simp [TrueSentenceBehaviour]

#print axioms Bridge4b.truth_eq

/-- Every code of a sentence is the code of an entry, and an index is computable. -/
theorem exists_index : ∃ v : ℕ → ℕ, Computable v ∧
    ∀ m, (fm m).ClosedBelow 0 → truthCode E (v m) = m := by
  classical
  have hex : ∀ m, ∃ n, (fm m).ClosedBelow 0 → truthCode E n = m := fun m => by
    by_cases h : (fm m).ClosedBelow 0
    · obtain ⟨φ, hφ⟩ := Bridge2.un_surj (fm m)
      obtain ⟨n, hn⟩ := E.sentence_complete φ ((Bridge2.spec_isArithSentence_iff _).2 (hφ ▸ h))
      exact ⟨n, fun _ => by rw [truthCode, hn, hφ, enc_dec]⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  refine ⟨fun m => Nat.find (hex m), ?_, fun m => Nat.find_spec (hex m)⟩
  have hcb : Primrec fun m : ℕ => Formula.cb 0 (fm m) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0))
  have hp : Computable₂ fun (m n : ℕ) => (!Formula.cb 0 (fm m) || decide (truthCode E n = m)) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp.comp
      (Primrec.not.comp (hcb.comp Primrec.fst)).to_comp
      (Primrec.eq.decide.to_comp.comp ((computable_truthCode E).comp Computable.snd)
        Computable.fst)
  have hf := Partrec.rfind (p := fun (m n : ℕ) =>
    Part.some (!Formula.cb 0 (fm m) || decide (truthCode E n = m))) hp.partrec.to₂
  refine hf.of_eq fun m => ?_
  have key : ∀ n, (!Formula.cb 0 (fm m) || decide (truthCode E n = m)) =
      decide ((fm m).ClosedBelow 0 → truthCode E n = m) := fun n => by
    by_cases hc : (fm m).ClosedBelow 0
    · simp [(Formula.cb_iff 0 _).2 hc, hc]
    · have : Formula.cb 0 (fm m) = false := by
        cases h : Formula.cb 0 (fm m)
        · rfl
        · exact absurd ((Formula.cb_iff 0 _).1 h) hc
      simp [this, hc]
  apply Part.eq_some_iff.2
  refine Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_true_iff]
    exact Nat.find_spec (hex m)
  · rw [Part.mem_some_iff, key, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min (hex m) hk

#print axioms Bridge4b.exists_index

/-- Outside the codes of sentences χ_TA is “no”. -/
theorem chiTA_eq_index {v : ℕ → ℕ} (hv : ∀ m, (fm m).ClosedBelow 0 → truthCode E (v m) = m) (m : ℕ) :
    chiTA m = (Formula.cb 0 (fm m) && TrueSentenceBehaviour E (v m)) := by
  by_cases hc : (fm m).ClosedBelow 0
  · rw [truth_eq, hv m hc, (Formula.cb_iff 0 _).2 hc, Bool.true_and]
  · have h1 : Formula.cb 0 (fm m) = false := by
      cases h : Formula.cb 0 (fm m)
      · rfl
      · exact absurd ((Formula.cb_iff 0 _).1 h) hc
    simp [h1, chiTA, hc]

#print axioms Bridge4b.chiTA_eq_index

/-- The sequence of the truth values is not computable. -/
theorem truth_not_computable : ¬ Computable (TrueSentenceBehaviour E) := fun h => by
  obtain ⟨v, hv, hvE⟩ := exists_index E
  have hcb : Primrec fun m : ℕ => Formula.cb 0 (fm m) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0))
  exact chiTA_not_computable
    (((Primrec.dom_bool₂ (fun a b : Bool => a && b)).to_comp.comp hcb.to_comp (h.comp hv)).of_eq
      fun m => (chiTA_eq_index E hvE m).symm)

#print axioms Bridge4b.truth_not_computable

/-- No computable method refutes it with certainty that the respondent asserts exactly the true sentences. -/
theorem truth_not_refutable :
    ¬ EffectivelyRefutableWithCertainty (ExactlyTrueSentencesHypothesis E) := fun h =>
  (CantorSpace.cor10_singleton _ (truth_not_computable E)).2
    ((Bridge.spec_effectivelyRefutableWithCertainty_iff _).1 h)

#print axioms Bridge4b.truth_not_refutable

/-- No computable method verifies it in the limit. -/
theorem truth_not_limitVerifiable :
    ¬ EffectivelyVerifiableInLimit (ExactlyTrueSentencesHypothesis E) := fun h =>
  (CantorSpace.cor10_singleton _ (truth_not_computable E)).1
    ((Bridge.spec_effectivelyVerifiableInLimit_iff _).1 h)

#print axioms Bridge4b.truth_not_limitVerifiable

/-! ## Refutation in the limit -/

/-- The union of a hypothesis verifiable in the limit and one that is verifiable with certainty, both by
computable methods, is verifiable in the limit by a computable method. -/
theorem effLimit_union {A B : Set Cantor} (hA : CantorSpace.EffLimitVerifiable A)
    (hB : CantorSpace.EffSurelyVerifiable B) : CantorSpace.EffLimitVerifiable (A ∪ B) := by
  obtain ⟨M, hM, hMA⟩ := hA
  obtain ⟨N, hN, hNB⟩ := hB
  let L : List Bool → ℕ → Bool := fun l n => Nat.rec false (fun k acc => acc || N (l.take (k + 1))) n
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have hL : ∀ l n, L l n = true ↔ ∃ k < n, N (l.take (k + 1)) = true := by
    intro l n
    induction n with
    | zero => simp [L]
    | succ n ih =>
      have : L l (n + 1) = (L l n || N (l.take (n + 1))) := rfl
      rw [this, Bool.or_eq_true, ih, Nat.exists_lt_succ_right]
  refine ⟨fun l => M l || (N [] || L l l.length), hor.comp hM (hor.comp (Computable.const _) ?_),
    fun ω => ?_⟩
  · refine Computable.nat_rec Computable.list_length (Computable.const false)
      (hor.comp (Computable.snd.comp Computable.snd) (hN.comp (Primrec.list_take.to_comp.comp
        (Computable.succ.comp (Computable.fst.comp Computable.snd)) Computable.fst))).to₂
  · have hlen : ∀ t, (pref ω t).length = t := fun t => CantorSpace.length_pref ω t
    have key : ∀ t, (N [] || L (pref ω t) (pref ω t).length) = true ↔
        ∃ k ≤ t, N (pref ω k) = true := fun t => by
      rw [Bool.or_eq_true, hL, hlen]
      constructor
      · rintro (h | ⟨k, hk, h⟩)
        · exact ⟨0, Nat.zero_le _, h⟩
        · rw [CantorSpace.take_pref ω (Nat.succ_le_of_lt hk)] at h
          exact ⟨k + 1, hk, h⟩
      · rintro ⟨k, hk, h⟩
        cases k with
        | zero => exact Or.inl h
        | succ k => exact Or.inr ⟨k, hk, by rwa [CantorSpace.take_pref ω hk]⟩
    rw [Set.mem_union, hMA, hNB]
    constructor
    · rintro (⟨s, hs⟩ | ⟨k, hk⟩)
      · exact ⟨s, fun t ht => by change (_ || _) = true; rw [hs t ht, Bool.true_or]⟩
      · exact ⟨k, fun t ht => by change (_ || _) = true; rw [(key t).2 ⟨k, ht, hk⟩, Bool.or_true]⟩
    · rintro ⟨s, hs⟩
      by_cases hB : ∃ k, N (pref ω k) = true
      · exact Or.inr hB
      · refine Or.inl ⟨s, fun t ht => ?_⟩
        rcases (Bool.or_eq_true_iff).1 (hs t ht) with h | h
        · exact h
        · obtain ⟨k, -, hk⟩ := (key t).1 h
          exact absurd ⟨k, hk⟩ hB

#print axioms Bridge4b.effLimit_union

/-- Reading the answers in another computable order, with “no” at the decidable places outside S, preserves
“effectively verifiable in the limit”. The method asks its questions in that order; by Theorem 16 it can
wait for the answers instead. -/
theorem effLimit_pull {H : Set Cantor} (hH : CantorSpace.EffLimitVerifiable H) {v : ℕ → ℕ}
    (hv : Computable v) {S : ℕ → Bool} (hS : Primrec S) :
    CantorSpace.EffLimitVerifiable {ω | (fun m => S m && ω (v m)) ∈ H} := by
  obtain ⟨M, hM, hMH⟩ := hH
  refine (Interactive.intEffLimitVerifiable_iff (α := Bool) _).1
    ⟨fun t => v t.length, fun t => M ((List.range t.length).map fun j =>
      S j && ((t[j]?).map Prod.snd).getD false), hv.comp Computable.list_length,
      hM.comp (Primrec.to_comp ?_), fun ω => ?_⟩
  · refine Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      ((Primrec.dom_bool₂ (fun a b : Bool => a && b)).comp (hS.comp Primrec.snd)
        (Primrec.option_getD.comp (Primrec.option_map
          (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.snd.comp Primrec.snd).to₂)
          (Primrec.const false))).to₂
  · have hrun : ∀ n, Interactive.run (fun t => v t.length) ω n =
        (List.range n).map fun j => (v j, ω (v j)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Interactive.run, ih]; simp [List.range_succ]
    refine (hMH _).trans (exists_congr fun s => forall_congr' fun t => forall_congr' fun _ => ?_)
    rw [hrun, ← Bridge.spec_boolPrefix_eq]
    refine iff_of_eq (congrArg (fun l => M l = true) ?_)
    simp only [boolPrefix, List.length_map, List.length_range]
    exact List.map_congr_left fun j hj => by simp [List.mem_range.1 hj]

#print axioms Bridge4b.effLimit_pull

/-- “Two given places have different answers, for some n” is effectively verifiable with certainty. -/
theorem effSurely_ne {w : ℕ → ℕ} (hw : Computable w) :
    CantorSpace.EffSurelyVerifiable {ω : Cantor | ∃ n, ω n ≠ ω (w n)} := by
  have hn : Computable fun l : List Bool => l.length.unpair.1 :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length)).to_comp
  have hget : Computable₂ fun (l : List Bool) (i : ℕ) => l[i]? := Primrec.list_getElem?.to_comp
  have hchk : Primrec₂ fun a b : Option Bool => decide ((a = some true ∧ b = some false) ∨
      (a = some false ∧ b = some true)) := Primrec₂.uncurry.1 (Primrec.dom_finite _)
  refine ⟨fun l => decide ((l[l.length.unpair.1]? = some true ∧ l[w l.length.unpair.1]? = some false) ∨
      (l[l.length.unpair.1]? = some false ∧ l[w l.length.unpair.1]? = some true)),
    hchk.to_comp.comp (hget.comp Computable.id hn) (hget.comp Computable.id (hw.comp hn)), fun ω => ?_⟩
  have hg : ∀ t i b, (pref ω t)[i]? = some b ↔ i < t ∧ ω i = b := fun t i b => by
    rw [show pref ω t = prefN ω t from rfl, Interactive.getElem?_prefN]
    split_ifs with h <;> simp [h]
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq, hg, CantorSpace.length_pref]
  constructor
  · rintro ⟨n, hne⟩
    refine ⟨Nat.pair n (max n (w n) + 1), ?_⟩
    have h1 : max n (w n) + 1 ≤ Nat.pair n (max n (w n) + 1) := Nat.right_le_pair _ _
    have h2 : n < Nat.pair n (max n (w n) + 1) := by omega
    have h3 : w n < Nat.pair n (max n (w n) + 1) := by omega
    simp only [Nat.unpair_pair, h2, h3, true_and]
    revert hne
    cases ω n <;> cases ω (w n) <;> simp
  · rintro ⟨t, h⟩
    refine ⟨t.unpair.1, fun he => ?_⟩
    rcases h with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩ <;> simp [h1, h2] at he

#print axioms Bridge4b.effSurely_ne

/-- A computable method refutes in the limit that the respondent asserts exactly the true sentences. -/
theorem truth_effLimitRefutable :
    CantorSpace.EffLimitVerifiable ({TrueSentenceBehaviour E}ᶜ : Set Cantor) := by
  obtain ⟨v, hv, hvE⟩ := exists_index E
  have hcb : Primrec fun m : ℕ => Formula.cb 0 (fm m) :=
    primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0))
  have h := effLimit_union (effLimit_pull Lucas.chiTA_effLimitRefutable hv hcb)
    (effSurely_ne (hv.comp (computable_truthCode E)))
  convert h using 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hne
    by_contra hcon
    simp only [not_or, not_not, not_exists] at hcon
    refine hne (funext fun n => ?_)
    have hc : Formula.cb 0 (fm (truthCode E n)) = true := (Formula.cb_iff 0 _).2 (by
      simpa [truthCode, dec_enc] using closed_un E n)
    have h1 := congrFun hcon.1 (truthCode E n)
    simp only [hc, Bool.true_and] at h1
    rw [hcon.2 n, h1, truth_eq]
  · rintro (h | ⟨n, h⟩) rfl
    · exact h (funext fun m => (chiTA_eq_index E hvE m).symm)
    · refine h ?_
      rw [truth_eq, truth_eq, hvE _ (by simpa [truthCode, dec_enc] using closed_un E n)]

#print axioms Bridge4b.truth_effLimitRefutable

end Bridge4b
