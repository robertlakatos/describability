import Bridge

/-!
# The specified statements, proved

The statements are word for word those of `Challenge.lean`. Each proof goes through the bridges of
`Bridge.lean` to a theorem of the repository. Two proofs contain a short argument of their own,
because the specification asks for slightly more than the theorem of the repository:

* `spec_21a` allows arbitrary real thresholds a < b, also outside [0, 1];
* `spec_22a` says that the method is not computable; this follows from Theorem 22(b).
-/

open MeasureTheory
open Describability
open Describability.CantorSpace (coin half)

/-- “The property ¬K cannot be verified even in the limit, neither by a computable nor by a non-computable method.” (Theorem 2, §B.2) -/
theorem spec_2 :
    ¬ ∃ M : Method, VerifiesInLimit M {ω : Behaviour | ω ∉ K} := by
  rintro ⟨M, hM⟩
  exact CantorSpace.thm2 ⟨M, fun ω => ((Bridge.spec_verifiesInLimit_iff M _).1 hM ω).symm⟩

#print axioms spec_2

/-- “Let H be a non-empty hypothesis that excludes every machine and is effectively verifiable in the limit. Then H contains continuum many behaviours. The same holds if H is effectively refutable with certainty.” (Theorem 9, §B.9) -/
theorem spec_9 (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (htestable : EffectivelyVerifiableInLimit H ∨
      EffectivelyRefutableWithCertainty H) :
    Cardinal.continuum ≤ Cardinal.mk H := by
  refine (Eq.ge ?_ : Cardinal.mk H ≥ Cardinal.continuum)
  rcases htestable with h | h
  · exact CantorSpace.thm9_limit ((Bridge.spec_effectivelyVerifiableInLimit_iff H).1 h) hne
      ((Bridge.spec_excludes_iff H).1 hexcludes)
  · exact CantorSpace.thm9_refutable ((Bridge.spec_effectivelyRefutableWithCertainty_iff H).1 h) hne
      ((Bridge.spec_excludes_iff H).1 hexcludes)

#print axioms spec_9

/-- “If a non-empty hypothesis that excludes every machine admits fewer than continuum many behaviours, then effectively it is neither verifiable in the limit nor refutable with certainty.” (Corollary 10, §B.10) -/
theorem spec_10 (H : Set Behaviour)
    (hne : H.Nonempty)
    (hexcludes : ∀ ω, ω ∈ H → ¬ Computable ω)
    (hsmall : Cardinal.mk H < Cardinal.continuum) :
    ¬ EffectivelyVerifiableInLimit H ∧
      ¬ EffectivelyRefutableWithCertainty H := by
  rw [Bridge.spec_effectivelyVerifiableInLimit_iff,
    Bridge.spec_effectivelyRefutableWithCertainty_iff]
  exact CantorSpace.cor10 hne ((Bridge.spec_excludes_iff H).1 hexcludes) hsmall

#print axioms spec_10

/-- “For every non-computable f the property KK_f is not effectively verifiable even in the limit.” (Corollary 10, §B.10) -/
theorem spec_10_KK (f : ℕ → Bool) (hf : ¬ Computable f) :
    ¬ EffectivelyVerifiableInLimit (KK f) := by
  rw [Bridge.spec_effectivelyVerifiableInLimit_iff, Bridge.spec_KK_eq]
  exact (CantorSpace.cor10_singleton f hf).1

#print axioms spec_10_KK

/-- “f has a witness format in which H is effectively refutable with certainty exactly if f is hyperarithmetical.” (Theorem 14, §B.14) -/
theorem spec_14 (f : ℕ → ℕ) :
    HasEffectivelyRefutableWitnessFormat f ↔ Hyperarithmetical f := by
  rw [Bridge.spec_hasFormat_iff, Bridge.spec_hyperarithmetical_iff]
  exact thm14_iff.symm

#print axioms spec_14

/-- “If z is unguessable and a local model wins every round on z, the model is not computable.” (Theorem 19(a), §B.19) -/
theorem spec_19a {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (z : ℕ → Question) (M : LocalModel d Q A Question)
    (hunguessable : Unguessable z) (hwins : WinsEveryRound G z M) :
    ¬ Computable M := by
  exact Bell.certifies_nonmachine ((Bridge.spec_everyTableLoses_iff G).1 heveryTableLoses)
    ((Bridge.spec_unguessable_iff z).1 hunguessable) ((Bridge.spec_winsEveryRound_iff G z M).1 hwins)

#print axioms spec_19a

/-- “In both games every table loses on at least one question.” (Appendix A.7) “The one-question-scarcity condition of Theorem 19(b) holds for CHSH.” -/
theorem chsh_game_conditions :
    (∀ t : AnswerTable 2 Bool Bool, ∃ q, chshGame t q = false) ∧
    (∀ q, ∃ t : AnswerTable 2 Bool Bool,
      ∀ q', q' ≠ q → chshGame t q' = true) := by
  constructor
  · intro t
    obtain ⟨q, hq⟩ := Bell.chsh_noPerfect (Bridge.table₂ t)
    exact ⟨q, by rw [Bridge.spec_chshGame_eq]; exact hq⟩
  · intro q
    obtain ⟨s, hs⟩ := Bell.chsh_critical q
    exact ⟨Bridge.table₂.symm s, fun q' hq' => by
      rw [Bridge.spec_chshGame_eq, Equiv.apply_symm_apply]; exact hs q' hq'⟩

#print axioms chsh_game_conditions

/-- “In both games every table loses on at least one question.” (Appendix A.7) “The one-question-scarcity condition of Theorem 19(b) holds for GHZ.” -/
theorem ghz_game_conditions :
    (∀ t : AnswerTable 3 Bool Bool, ∃ q, ghzGame t q = false) ∧
    (∀ q, ∃ t : AnswerTable 3 Bool Bool,
      ∀ q', q' ≠ q → ghzGame t q' = true) := by
  constructor
  · intro t
    obtain ⟨q, hq⟩ := Bell.ghz_noPerfect (Bridge.table₃ t)
    exact ⟨q, by rw [Bridge.spec_ghzGame_eq]; exact hq⟩
  · intro q
    obtain ⟨s, hs⟩ := Bell.ghz_critical q
    exact ⟨Bridge.table₃.symm s, fun q' hq' => by
      rw [Bridge.spec_ghzGame_eq, Equiv.apply_symm_apply]; exact hs q' hq'⟩

#print axioms ghz_game_conditions

/-- “In the GHZ game, three separate devices that win every round cannot all be machines.” (Theorem 19(a), §B.19) -/
theorem spec_19a_GHZ (z : ℕ → Bool × Bool) (D : GHZDevices)
    (hunguessable : Unguessable z) (hwins : GHZDevicesWinEveryRound D z) :
    ¬ ∀ i : Fin 3, Computable (D i) := by
  intro h
  exact Bell.ghz_certifies ((Bridge.spec_unguessable_iff z).1 hunguessable)
    ((Bridge.spec_ghzDevicesWin_iff D z).1 hwins)
    ⟨Bridge.computable_ghzDevice (h 0) 0, Bridge.computable_ghzDevice (h 1) 1,
      Bridge.computable_ghzDevice (h 2) 2⟩

#print axioms spec_19a_GHZ

/-- “If for every question there is a table that wins on all the others, a computable local model wins every round on z exactly if z is not unguessable.” (Theorem 19(b), §B.19) -/
theorem spec_19b {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Primcodable Q]
    [Fintype A] [DecidableEq A] [Primcodable A]
    [Fintype Question] [DecidableEq Question] [Primcodable Question]
    (hdevices : d = 2 ∨ d = 3)
    (G : Game d Q A Question)
    (heveryTableLoses : ∀ t, ∃ q, G t q = false)
    (honeQuestionCanBeSacrificed :
      ∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true)
    (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧ WinsEveryRound G z M) ↔
      ¬ Unguessable z := by
  simp only [Bridge.spec_winsEveryRound_iff, Bridge.spec_unguessable_iff]
  exact Bell.localMachine_iff ((Bridge.spec_everyTableLoses_iff G).1 heveryTableLoses)
    ((Bridge.spec_oneQuestionSacrificed_iff G).1 honeQuestionCanBeSacrificed) z

#print axioms spec_19b

/-- “The one-question-scarcity condition holds for CHSH and GHZ.” (Theorem 19(b), §B.19) -/
theorem spec_19b_CHSH (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 2 Bool Bool (Bool × Bool),
      Computable M ∧ WinsEveryRound chshGame z M) ↔ ¬ Unguessable z := by
  rw [Bridge.exists_machine_table_iff Bridge.table₂ Bridge.spec_chshGame_eq,
    Bridge.spec_unguessable_iff]
  exact Bell.chsh_iff z

#print axioms spec_19b_CHSH

/-- “The one-question-scarcity condition holds for CHSH and GHZ.” (Theorem 19(b), §B.19) -/
theorem spec_19b_GHZ (z : ℕ → Bool × Bool) :
    (∃ M : LocalModel 3 Bool Bool (Bool × Bool),
      Computable M ∧ WinsEveryRound ghzGame z M) ↔ ¬ Unguessable z := by
  rw [Bridge.exists_machine_table_iff Bridge.table₃ Bridge.spec_ghzGame_eq,
    Bridge.spec_unguessable_iff]
  exact Bell.ghz_iff z

#print axioms spec_19b_GHZ

/-- “Each question and verdict is an event, that is, has a probability.” (Appendix A.6; measurability of the eventual ‘yes’ event follows from the measurability of the individual verdict events.) -/
theorem settledYesEvent_measurable (J : RandomizedMethod) (ω : Behaviour) :
    MeasurableSet (SettledYesEvent J ω) := by
  rw [Bridge.spec_settledYesEvent_eq]
  exact RandomJudge.measurableSet_settles ((Bridge.spec_verdictEvent_iff J.verdict).1 J.verdict_event) ω

#print axioms settledYesEvent_measurable

/-- “If a < b, Pω ≥ b on H and Pω ≤ a outside H, then H is verifiable in the limit without randomness; if the judge is computable, effectively so.” (Theorem 21(a), §B.21) -/
theorem spec_21a (μ : MeasureTheory.Measure Behaviour)
    (hfair : IsFairCoinMeasure μ)
    (J : RandomizedMethod) (H : Set Behaviour)
    (a b : ℝ) (hab : a < b)
    (hinside : ∀ ω, ω ∈ H → b ≤ ProbabilityOfYes μ J ω)
    (houtside : ∀ ω, ω ∉ H → ProbabilityOfYes μ J ω ≤ a) :
    (∃ M : Method, VerifiesInLimit M H) ∧
      (ComputableRandomizedMethod J →
        ∃ M : Method, Computable M ∧ VerifiesInLimit M H) := by
  obtain rfl := (Bridge.spec_isFairCoinMeasure_iff μ).1 hfair
  have hm := (Bridge.spec_verdictEvent_iff J.verdict).1 J.verdict_event
  simp only [Bridge.spec_probabilityOfYes_eq] at hinside houtside
  constructor
  · rw [Bridge.spec_verifiableInLimit_iff]
    obtain ⟨M, hM⟩ := RandomJudge.cutpoint_limitVerifiable (coin half) hm a
    refine ⟨M, fun ω => Iff.trans ⟨fun h => hab.trans_le (hinside ω h), fun h => ?_⟩ (hM ω)⟩
    by_contra hω
    exact absurd h (not_lt.2 (houtside ω hω))
  · intro hJ
    change EffectivelyVerifiableInLimit H
    rw [Bridge.spec_effectivelyVerifiableInLimit_iff]
    -- the threshold may be taken between max a 0 and b, unless b ≤ 0; then H is everything
    rcases lt_or_ge 0 b with hb | hb
    · obtain ⟨m, n, h1, h2⟩ := RandomJudge.exists_threshold (le_max_right a 0) (max_lt hab hb)
      obtain ⟨V, hV, hVs⟩ :=
        RandomJudge.cutpoint_eff ((Bridge.spec_computableRandomizedMethod_iff J).1 hJ).1
      refine ⟨V (m, n), hV.comp (Computable.const _) Computable.id, fun ω =>
        Iff.trans ⟨fun h => h2.trans_le (hinside ω h), fun h => ?_⟩ (hVs m n ω)⟩
      by_contra hω
      exact absurd h (not_lt.2 ((houtside ω hω).trans ((le_max_left a 0).trans h1)))
    · have hall : ∀ ω, ω ∈ H := fun ω => by
        by_contra hω
        exact absurd (measureReal_nonneg (μ := coin half) (s := RandomJudge.Settles _ ω))
          (not_le.2 ((houtside ω hω).trans_lt (hab.trans_le hb)))
      exact ⟨fun _ => true, Computable.const true, fun ω => ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
        fun _ => hall ω⟩⟩

#print axioms spec_21a

/-- “K is verifiable in the limit by some non-computable method.” (Theorem 22(a), §B.22) -/
theorem spec_22a : ∃ M : Method, ¬ Computable M ∧ VerifiesInLimit M K := by
  obtain ⟨M, hM⟩ := (Bridge.spec_verifiableInLimit_iff K).2 MachineSide.K_limitVerifiable
  exact ⟨M, fun hc => MachineSide.K_not_effLimitVerifiable
    ((Bridge.spec_effectivelyVerifiableInLimit_iff K).1 ⟨M, hc, hM⟩), hM⟩

#print axioms spec_22a

/-- “K is not effectively verifiable in the limit.” (Theorem 22(b), §B.22) -/
theorem spec_22b :
    ¬ EffectivelyVerifiableInLimit K ∧
      (∀ M : Method, Computable M →
        (∀ ω, Computable ω → EventuallySaysYes M ω) →
        ∃ s : List Bool, ∀ t : List Bool,
          (∃ u, t = s ++ u) → M t = true) := by
  refine ⟨fun h => MachineSide.K_not_effLimitVerifiable
    ((Bridge.spec_effectivelyVerifiableInLimit_iff K).1 h), fun M hM h => ?_⟩
  obtain ⟨σ, hσ⟩ := MachineSide.exists_cone hM fun ω hω =>
    (Bridge.spec_eventuallySaysYes_iff M ω).1 (h ω hω)
  exact ⟨σ, fun t ht => hσ t (by obtain ⟨u, rfl⟩ := ht; exact List.prefix_append σ u)⟩

#print axioms spec_22b
