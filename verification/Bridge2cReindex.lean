import Bridge2cProofs

/-!
# The canonical Tarski behaviour and the repository's y*

`code E n` is the code of the de Bruijn translation of the n-th sentence; it is a computable function
onto the codes of the sentences. The canonical behaviour of the specification is y* read along it
(`canonical_eq`), so it is not computable, and {y*} is effectively refutable because the repository's
H5 is (`refutable`). The last section bridges the witness formats of Theorem 14.
-/

open Describability Describability.Formula

namespace Bridge2c

open Bridge2

variable (E : ArithmeticEnumeration)

/-- The code of the translation of the n-th sentence. -/
def code (n : ℕ) : ℕ := enc (un (E.sentence n))

/-- The codes of the translations are computable. -/
theorem computable_code : Computable (code E) := by
  obtain ⟨x, hx, hraw⟩ := exists_raw E.sentenceCode_computable E.sentenceCode_correct
  exact ((primrec_enc.comp primrec_unR).to_comp.comp hx).of_eq fun n => by rw [unR, hraw, code]

#print axioms Bridge2c.computable_code

/-- The translations are sentences. -/
theorem closed_un (n : ℕ) : (un (E.sentence n)).ClosedBelow 0 :=
  (spec_isArithSentence_iff _).1 (E.sentence_is_sentence n)

#print axioms Bridge2c.closed_un

/-- The codes of the translations are codes of sentences. -/
theorem closed_code (n : ℕ) : (fm (code E n)).ClosedBelow 0 := by
  rw [fm, code, dec_enc]; exact closed_un E n

#print axioms Bridge2c.closed_code

/-- Every sentence of the repository is the translation of some sentence of the enumeration. -/
theorem exists_index (m : ℕ) :
    ∃ n, (!Formula.cb 0 (fm m) || decide (code E n = m)) = true := by
  by_cases h : (fm m).ClosedBelow 0
  · obtain ⟨φ, hφ⟩ := un_surj (fm m)
    obtain ⟨n, hn⟩ := E.sentence_complete φ ((spec_isArithSentence_iff _).2 (hφ ▸ h))
    refine ⟨n, ?_⟩
    rw [Bool.or_eq_true, decide_eq_true_iff]
    exact Or.inr (by rw [code, hn, hφ, enc_dec])
  · refine ⟨0, ?_⟩
    rw [Bool.or_eq_true, Bool.not_eq_true']
    exact Or.inl (Bool.eq_false_iff.2 fun h' => h ((cb_iff 0 _).1 h'))

#print axioms Bridge2c.exists_index

/-- An index of the sentence with code m. -/
noncomputable def index (m : ℕ) : ℕ := Nat.find (exists_index E m)

/-- The index belongs to the sentence with code m. -/
theorem code_index {m : ℕ} (h : (fm m).ClosedBelow 0) : code E (index E m) = m := by
  rcases Bool.or_eq_true_iff.1 (Nat.find_spec (exists_index E m)) with h' | h'
  · rw [(cb_iff 0 _).2 h] at h'; exact Bool.noConfusion h'
  · exact of_decide_eq_true h'

#print axioms Bridge2c.code_index

/-- The index is computable. -/
theorem computable_index : Computable (index E) := by
  have hp : Computable₂ fun (m n : ℕ) => (!Formula.cb 0 (fm m) || decide (code E n = m)) :=
    (Primrec.dom_bool₂ (fun a b : Bool => a || b)).to_comp.comp
      (Primrec.not.comp (SentEnum.primrec_cb0.comp Primrec.fst)).to_comp
      (Primrec.eq.decide.to_comp.comp ((computable_code E).comp Computable.snd) Computable.fst)
  refine (Partrec.rfind (p := fun (m n : ℕ) =>
    Part.some (!Formula.cb 0 (fm m) || decide (code E n = m))) hp.partrec.to₂).of_eq fun m =>
      Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩)
  · rw [Part.mem_some_iff]; exact (Nat.find_spec (exists_index E m)).symm
  · rw [Part.mem_some_iff]; exact (Bool.eq_false_iff.2 (Nat.find_min (exists_index E m) hk)).symm

#print axioms Bridge2c.computable_index

/-- An instance φ(m) is true exactly if the corresponding instance of the translation is. -/
theorem true_inst_iff (x m : ℕ) (φ : ArithFormula)
    (h : (Formula.ex ((un φ).rename (bnd x))).ClosedBelow 0) :
    TrueInNat (φ.subst x (arithNumeral m)) ↔
      Sentence.IsTrue (Sentence.exInst ((un φ).rename (bnd x)) h m) := by
  have h1 : scons m ρ₀ ∘ bnd x = Function.update (fun _ => 0 : ℕ → ℕ) x m := by
    funext y
    by_cases hy : y = x <;> simp [bnd, hy, scons, ρ₀]
  refine (holds_subst (fun _ => 0) x m φ).trans <|
    (holds_iff (M := standardArithmetic) _ φ).trans <|
    (iff_of_eq (congrArg (fun r => SatM standardArithmetic r (un φ)) h1.symm)).trans <|
    (satM_rename (M := standardArithmetic) (bnd x) (scons m ρ₀) (un φ)).symm.trans <|
    (satM_std (scons m ρ₀) _).trans (sat_inst0 _ m).symm

#print axioms Bridge2c.true_inst_iff

/-- The least witnesses of the specification are those of the repository. -/
theorem leastWitness_eq (n : ℕ) (ψ : ArithFormula) (hψ : E.sentence n = ψ)
    (hc : (un ψ).ClosedBelow 0) : TarskiLeastWitness E n = wStar (un ψ) hc := by
  classical
  unfold TarskiLeastWitness
  rw [hψ]
  cases ψ with
  | eq a b => rfl
  | lt a b => rfl
  | neg ψ => rfl
  | and ψ χ => rfl
  | «exists» x ψ =>
    have key := fun m => true_inst_iff x m ψ hc
    change (if h : ∃ m, TrueInNat (ψ.subst x (arithNumeral m)) then Nat.find h else 0) =
      if h : ∃ m, Sentence.IsTrue (Sentence.exInst ((un ψ).rename (bnd x)) hc m) then
        Nat.find h else 0
    by_cases hex : ∃ m, TrueInNat (ψ.subst x (arithNumeral m))
    · have hex' := (exists_congr key).1 hex
      rw [dite_eq_left hex, dite_eq_left hex']
      exact Nat.find_congr' (key _)
    · rw [dite_eq_right hex, dite_eq_right fun h => hex ((exists_congr key).2 h)]

#print axioms Bridge2c.leastWitness_eq

/-- The canonical behaviour of the specification is the repository's y*, read along the codes. -/
theorem canonical_eq (n : ℕ) :
    CanonicalTarskiBehaviour E n = Encodable.encode (yNStar (code E n)) := by
  classical
  rw [CanonicalTarskiBehaviour, code, yNStar_enc _ (closed_un E n), yStar,
    leastWitness_eq E n _ rfl (closed_un E n)]
  congr 2
  rw [Bool.eq_iff_iff, bit_iff, spec_trueInNat_iff, decide_eq_true_iff]; rfl

#print axioms Bridge2c.canonical_eq

/-! ## Reading a behaviour of the specification as one of the repository -/

/-- The pair coded by a number. -/
def entry (k : ℕ) : Bool × ℕ := (Encodable.decode k).getD (false, 0)

/-- Decoding a pair is computable. -/
theorem computable_entry : Computable entry :=
  Computable.option_getD Computable.decode (Computable.const _)

#print axioms Bridge2c.computable_entry

/-- The m-th answer in the repository's numbering, read from a list of answers. -/
noncomputable def readL (l : List ℕ) (m : ℕ) : Bool × ℕ :=
  bif Formula.cb 0 (fm m) then entry (l.getD (index E m) 0) else (false, 0)

/-- The behaviour in the repository's numbering. -/
noncomputable def readB (y : NatBehaviour) (m : ℕ) : Bool × ℕ :=
  bif Formula.cb 0 (fm m) then entry (y (index E m)) else (false, 0)

/-- The canonical behaviour is read as y*. -/
theorem readB_canonical : readB E (CanonicalTarskiBehaviour E) = yNStar := by
  funext m
  by_cases h : (fm m).ClosedBelow 0
  · rw [readB, (cb_iff 0 _).2 h, canonical_eq, code_index E h]
    simp [entry]
  · rw [readB, Bool.eq_false_iff.2 fun h' => h ((cb_iff 0 _).1 h'), yNStar_mem.1 m h]
    rfl

#print axioms Bridge2c.readB_canonical

/-- Membership in H5 in terms of the repository's H5. -/
theorem mem_H5_iff (y : NatBehaviour) : y ∈ _root_.H5 E ↔
    (∀ n, y n = Encodable.encode (entry (y (index E (code E n))))) ∧ readB E y ∈ H5N := by
  rw [spec_H5_eq, prop13_singleton, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    refine ⟨fun n => ?_, readB_canonical E⟩
    rw [canonical_eq E (index E (code E n)), code_index E (closed_code E n), canonical_eq]
    simp [entry]
  · rintro ⟨h1, h2⟩
    funext n
    rw [h1 n, canonical_eq, ← h2, readB, (cb_iff 0 _).2 (closed_code E n)]
    rfl

#print axioms Bridge2c.mem_H5_iff

/-- The canonical behaviour is not computable. -/
theorem canonical_not_computable : ¬ Computable (CanonicalTarskiBehaviour E) := fun h =>
  prop13_excludes yNStar yNStar_mem <| by
    rw [← readB_canonical E]
    exact Computable.cond SentEnum.primrec_cb0.to_comp
      (computable_entry.comp (h.comp (computable_index E))) (Computable.const _)

#print axioms Bridge2c.canonical_not_computable

/-! ## The refuting method -/

/-- The first L answers in the repository's numbering, read from a list. -/
noncomputable def readSeg (l : List ℕ) (L : ℕ) : List (Bool × ℕ) := (List.range L).map (readL E l)

/-- Reading an initial segment is computable. -/
theorem computable_readSeg : Computable₂ (readSeg E) := by
  have hg : Computable₂ (readL E) :=
    Computable.cond (SentEnum.primrec_cb0.to_comp.comp Computable.snd)
      (computable_entry.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
        ((computable_index E).comp Computable.snd))) (Computable.const _)
  have h : Computable₂ fun (a : List ℕ × ℕ) (p : ℕ × List (Bool × ℕ)) =>
      p.2 ++ [readL E a.1 p.1] :=
    Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec Computable.snd (Computable.const []) h).of_eq fun a => ?_
  obtain ⟨l, L⟩ := a
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [readSeg, List.range_succ, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [← ih]

#print axioms Bridge2c.computable_readSeg

/-- An answer that is not the code of the answer to the same sentence at its chosen index. -/
noncomputable def badCode (l : List ℕ) (n : ℕ) : Bool :=
  decide (index E (code E n) < l.length) &&
    !decide (l.getD n 0 = Encodable.encode (entry (l.getD (index E (code E n)) 0)))

/-- The repository's method rejects the first L answers, and all of them are visible. -/
noncomputable def badSeg (M : List (Bool × ℕ) → Bool) (l : List ℕ) (L : ℕ) : Bool :=
  (List.range L).all (fun m => decide (index E m < l.length)) && M (readSeg E l L)

/-- The refuting method. -/
noncomputable def refuter (M : List (Bool × ℕ) → Bool) (l : List ℕ) : Bool :=
  (List.range l.length).any (badCode E l) || (List.range (l.length + 1)).any (badSeg E M l)

/-- The refuting method is computable. -/
theorem computable_refuter {M : List (Bool × ℕ) → Bool} (hM : Computable M) :
    Computable (refuter E M) := by
  have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
  have hor : Computable₂ (fun a b : Bool => a || b) := (Primrec.dom_bool₂ _).to_comp
  have hnot : Computable (fun a : Bool => !a) := (Primrec.dom_bool _).to_comp
  have hget : Computable₂ fun (l : List ℕ) (n : ℕ) => l.getD n 0 := (Primrec.list_getD 0).to_comp
  have hlt : Computable₂ fun (a b : ℕ) => decide (a < b) := Primrec.nat_lt.decide.to_comp
  have hic : Computable fun p : List ℕ × ℕ => index E (code E p.2) :=
    (computable_index E).comp ((computable_code E).comp Computable.snd)
  have h1 : Computable₂ (badCode E) := hand.comp
    (hlt.comp hic (Computable.list_length.comp Computable.fst))
    (hnot.comp (Primrec.eq.decide.to_comp.comp (hget.comp Computable.fst Computable.snd)
      (Computable.encode.comp (computable_entry.comp (hget.comp Computable.fst hic)))))
  have hv : Computable₂ fun (p : List ℕ × ℕ) (m : ℕ) => decide (index E m < p.1.length) :=
    hlt.comp ((computable_index E).comp Computable.snd)
      (Computable.list_length.comp (Computable.fst.comp Computable.fst))
  have h2 : Computable₂ (badSeg E M) := hand.comp
    (CantorSpace.computable_list_all (Primrec.list_range.to_comp.comp Computable.snd) hv)
    (hM.comp (computable_readSeg E))
  exact hor.comp
    (CantorSpace.computable_list_any (Primrec.list_range.to_comp.comp Computable.list_length) h1)
    (CantorSpace.computable_list_any (Primrec.list_range.to_comp.comp
      (Primrec.succ.to_comp.comp Computable.list_length)) h2)

#print axioms Bridge2c.computable_refuter

/-- A visible answer. -/
theorem getD_natPrefix (y : NatBehaviour) {n L : ℕ} (h : n < L) : (natPrefix y L).getD n 0 = y n := by
  simp [natPrefix, List.getD_eq_getElem?_getD, h]

#print axioms Bridge2c.getD_natPrefix

/-- The length of an initial segment. -/
theorem length_natPrefix (y : NatBehaviour) (L : ℕ) : (natPrefix y L).length = L := by
  simp [natPrefix]

#print axioms Bridge2c.length_natPrefix

/-- If all answers needed are visible, the segment is read correctly. -/
theorem readSeg_natPrefix (y : NatBehaviour) {K L : ℕ} (h : ∀ m < L, index E m < K) :
    readSeg E (natPrefix y K) L = prefN (readB E y) L := by
  rw [← Bridge.map_range_eq, readSeg]
  refine List.map_congr_left fun m hm => ?_
  rw [readL, readB, getD_natPrefix y (h m (List.mem_range.1 hm))]

#print axioms Bridge2c.readSeg_natPrefix

/-- H5 is effectively refutable with certainty. -/
theorem refutable : EffectivelyRefutableNatWithCertainty (_root_.H5 E) := by
  obtain ⟨M, hM, hiff⟩ := prop13_refutable
  refine ⟨refuter E M, computable_refuter E hM, fun y => ?_⟩
  rw [mem_H5_iff, not_and_or, hiff, not_forall]
  simp only [refuter, badCode, badSeg, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.mem_range,
    length_natPrefix]
  constructor
  · rintro (⟨n, hn⟩ | ⟨L, hL⟩)
    · refine ⟨max n (index E (code E n)) + 1, Or.inl ⟨n, by omega, by omega, ?_⟩⟩
      rwa [getD_natPrefix y (by omega), getD_natPrefix y (by omega)]
    · let K := (Finset.range L).sup (index E) + L + 1
      have hK : ∀ m < L, index E m < K := fun m hm => by
        have := Finset.le_sup (f := index E) (Finset.mem_range.2 hm); omega
      exact ⟨K, Or.inr ⟨L, by omega, hK, by rw [readSeg_natPrefix E y hK]; exact hL⟩⟩
  · rintro ⟨K, ⟨n, hn, hi, h⟩ | ⟨L, -, hK, h⟩⟩
    · rw [getD_natPrefix y hn, getD_natPrefix y hi] at h
      exact Or.inl ⟨n, h⟩
    · rw [readSeg_natPrefix E y hK] at h
      exact Or.inr ⟨L, h⟩

#print axioms Bridge2c.refutable

/-- H5 has no computable element. -/
theorem excludes : ∀ y, y ∈ _root_.H5 E → ¬ Computable y := by
  intro y hy
  rw [spec_H5_eq, Set.mem_singleton_iff] at hy
  exact hy ▸ canonical_not_computable E

#print axioms Bridge2c.excludes

/-- The functional that reads off the truth values makes H5 a witness format of true arithmetic. -/
theorem trueArithmetic_format : ∃ Φ : TuringFunctional,
    IsWitnessFormat (TrueArithmeticCharacteristic E) Φ (_root_.H5 E) ∧
      EffectivelyRefutableNatWithCertainty (_root_.H5 E) := by
  refine ⟨⟨fun p => bif decide (p.2 < p.1.length) then
      some (bif (entry (p.1.getD p.2 0)).1 then 1 else 0) else none, ?_, ?_⟩,
    ⟨⟨_, canonical_mem E⟩, fun y hy n => ⟨n + 1, ?_⟩⟩, refutable E⟩
  · have hget : Computable fun p : List ℕ × ℕ => p.1.getD p.2 0 := (Primrec.list_getD 0).to_comp
    exact Computable.cond (Primrec.nat_lt.decide.to_comp.comp Computable.snd
        (Computable.list_length.comp Computable.fst))
      (Computable.option_some.comp (Computable.cond (Computable.fst.comp
        (computable_entry.comp hget)) (Computable.const 1) (Computable.const 0)))
      (Computable.const none)
  · rintro s _ n a ⟨u, rfl⟩ h
    by_cases hn : n < s.length
    · simp only [hn, decide_true, Bool.cond_true, List.length_append, Nat.lt_add_right u.length hn,
        List.getD_append s u 0 n hn] at h ⊢
      exact h
    · simp [hn] at h
  · have h1 : (entry (y n)).1 = TarskiTruthBit E n := fst_of_mem E hy n
    simp only [length_natPrefix, Nat.lt_succ_self, decide_true, Bool.cond_true,
      getD_natPrefix y (Nat.lt_succ_self n), h1, TrueArithmeticCharacteristic,
      Option.some.injEq]
    by_cases ht : TrueInNat (E.sentence n)
    · rw [(bit_iff E n).2 ht, ite_eq_left ht]; rfl
    · rw [(bit_false_iff E n).2 ht, ite_eq_right ht]; rfl

#print axioms Bridge2c.trueArithmetic_format

/-! ## Witness formats (Theorem 14) -/

/-- Formats of the two sides with a condition on H that means the same on both sides. -/
theorem spec_format_iff (f : ℕ → ℕ) {P Q : Set NatBehaviour → Prop} (h : ∀ H, P H ↔ Q H) :
    (∃ (Φ : TuringFunctional) (H : Set NatBehaviour), IsWitnessFormat f Φ H ∧ P H) ↔
      ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧ Q H := by
  constructor
  · rintro ⟨Φ, H, h1, h2⟩
    exact ⟨_, H, (Bridge.spec_isWitnessFormat_iff f Φ H).1 h1, (h H).1 h2⟩
  · rintro ⟨Φ, H, h1, h2⟩
    obtain ⟨Φ', h'⟩ := (Bridge.spec_exists_witnessFormat_iff f H).2 ⟨Φ, h1⟩
    exact ⟨Φ', H, h', (h H).2 h2⟩

#print axioms Bridge2c.spec_format_iff

/-- Effectively verifiable in the limit, for natural-number answers. -/
theorem spec_effLimitNat_iff (H : Set NatBehaviour) :
    (∃ M : NatMethod, Computable M ∧
      ∀ y, y ∈ H ↔ ∃ N, ∀ n, N ≤ n → M (natPrefix y n) = true) ↔ EffLimitVerifiableN H := by
  simp only [Bridge.spec_natPrefix_eq]; rfl

#print axioms Bridge2c.spec_effLimitNat_iff

/-- Σ¹₁ sets of behaviours. -/
theorem spec_sigma11NatClass_iff (H : Set NatBehaviour) : Sigma11NatClass H ↔ Sigma11Cl H := by
  simp only [Sigma11NatClass, Bridge.spec_natPrefix_eq]
  exact ⟨fun ⟨T, hT, h⟩ => ⟨fun a b => T (a, b), hT, h⟩,
    fun ⟨B, hB, h⟩ => ⟨fun p => B p.1 p.2, hB, h⟩⟩

#print axioms Bridge2c.spec_sigma11NatClass_iff

/-- Formats refutable with certainty exist exactly for the hyperarithmetical functions. -/
theorem spec_refutableFormat_iff (f : ℕ → ℕ) :
    HasEffectiveNatRefutableWitnessFormat f ↔ Hyperarithmetical f :=
  (Bridge.spec_hasFormat_iff f).trans
    (thm14_iff.symm.trans (Bridge.spec_hyperarithmetical_iff f).symm)

#print axioms Bridge2c.spec_refutableFormat_iff

/-- Formats verifiable in the limit exist exactly for the hyperarithmetical functions. -/
theorem spec_limitFormat_iff (f : ℕ → ℕ) :
    HasEffectiveNatLimitWitnessFormat f ↔ Hyperarithmetical f :=
  (spec_format_iff f spec_effLimitNat_iff).trans
    (thm14_iff_limit.symm.trans (Bridge.spec_hyperarithmetical_iff f).symm)

#print axioms Bridge2c.spec_limitFormat_iff

/-- Σ¹₁ formats exist exactly for the hyperarithmetical functions. -/
theorem spec_sigma11Format_iff (f : ℕ → ℕ) :
    HasSigma11NatWitnessFormat f ↔ Hyperarithmetical f :=
  (spec_format_iff f spec_sigma11NatClass_iff).trans
    (thm14_iff_sigma11.symm.trans (Bridge.spec_hyperarithmetical_iff f).symm)

#print axioms Bridge2c.spec_sigma11Format_iff

end Bridge2c
