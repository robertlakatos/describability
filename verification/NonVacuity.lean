import Challenge

/-!
# The notions of the specification are not empty

For every notion that `Challenge.lean` defines there is an example that has it and an example that
does not. The file uses only `Challenge.lean` and Mathlib: neither the bridges nor any theorem of
the repository, and none of the statements that `Challenge.lean` leaves unproved. Several negative
examples are obtained by counting: there are only countably many computable functions.

Version 3 of the specification failed exactly here: its notions were `True` (`history/`).
-/

open MeasureTheory
open scoped ENNReal

namespace NonVacuity

/-! ### Counting -/

/-- There are only countably many computable functions between two coded types. -/
theorem countable_computable {α β : Type} [Primcodable α] [Primcodable β] :
    {f : α → β | Computable f}.Countable := by
  refine Set.MapsTo.countable_of_injOn (t := Set.range Nat.Partrec.Code.eval)
    (f := fun f : α → β => fun n => Part.bind (Encodable.decode (α := α) n)
      fun a => (Part.some (f a)).map Encodable.encode) ?_ ?_ (Set.countable_range _)
  · intro f hf
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hf
    exact ⟨c, hc⟩
  · intro f _ g _ h
    funext a
    have := congrFun h (Encodable.encode a)
    simpa using this

#print axioms NonVacuity.countable_computable

/-- If each object is determined by a computable function, there are only countably many. -/
theorem countable_of_determined {α β γ : Type} [Primcodable α] [Primcodable β] {S : Set γ}
    (R : (α → β) → γ → Prop) (h : ∀ x ∈ S, ∃ f, Computable f ∧ R f x)
    (hR : ∀ f x y, R f x → R f y → x = y) : S.Countable := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Set.countable_empty
  have : Nonempty (α → β) := ⟨(h x₀ hx₀).choose⟩
  choose! F hF using h
  exact Set.MapsTo.countable_of_injOn (f := F) (fun x hx => (hF x hx).1)
    (fun x hx y hy hxy => hR _ _ _ (hF x hx).2 (hxy ▸ (hF y hy).2)) countable_computable

#print axioms NonVacuity.countable_of_determined

/-- An uncountable type has an element outside any countable set. -/
theorem exists_not_mem {γ : Type} [Uncountable γ] {S : Set γ} (h : S.Countable) : ∃ x, x ∉ S := by
  by_contra hc
  push Not at hc
  exact Set.not_countable_univ (h.mono fun x _ => hc x)

#print axioms NonVacuity.exists_not_mem

/-- There are uncountably many sets of numbers (Cantor). -/
instance : Uncountable (Set ℕ) := ⟨fun _ => by
  obtain ⟨F, hF⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective F hF⟩

/-- There are uncountably many behaviours. -/
instance : Uncountable (ℕ → Bool) := by
  classical
  exact Function.Injective.uncountable (f := fun (A : Set ℕ) n => decide (n ∈ A)) fun A B h =>
    Set.ext fun n => by simpa using congrFun h n

/-- There are uncountably many functions on the natural numbers. -/
instance : Uncountable (ℕ → ℕ) :=
  Function.Injective.uncountable (f := fun (ω : ℕ → Bool) n => (ω n).toNat) fun ω ω' h =>
    funext fun n => by
      have h : (ω n).toNat = (ω' n).toNat := congrFun h n
      revert h; cases ω n <;> cases ω' n <;> simp

/-- There are uncountably many sets of behaviours. -/
instance : Uncountable (Set Behaviour) :=
  (Set.singleton_injective (α := Behaviour)).uncountable

/-- There are uncountably many sets of behaviours with natural-number answers. -/
instance : Uncountable (Set NatBehaviour) :=
  (Set.singleton_injective (α := NatBehaviour)).uncountable

/-! ### Behaviours, prefixes, methods -/

/-- A prefix has the expected value, and prefixes separate behaviours. -/
theorem boolPrefix_examples :
    boolPrefix (fun n => n == 0) 2 = [true, false] ∧
    boolPrefix (fun _ => true) 1 ≠ boolPrefix (fun _ => false) 1 := by
  decide

#print axioms NonVacuity.boolPrefix_examples

/-- One method eventually says yes, another does not. -/
theorem eventuallySaysYes_examples (ω : Behaviour) :
    EventuallySaysYes (fun _ => true) ω ∧ ¬ EventuallySaysYes (fun _ => false) ω :=
  ⟨⟨0, fun _ _ => rfl⟩, fun ⟨N, h⟩ => Bool.false_ne_true (h N le_rfl)⟩

#print axioms NonVacuity.eventuallySaysYes_examples

/-- Saying yes once is not enough: only a yes that stays counts. -/
theorem eventuallySaysYes_not_once (ω : Behaviour) :
    ¬ EventuallySaysYes (fun s => s.length == 1) ω := by
  rintro ⟨N, h⟩
  have := h (N + 2) (by omega)
  simp [boolPrefix] at this

#print axioms NonVacuity.eventuallySaysYes_not_once

/-- A method that verifies one hypothesis in the limit and not another. -/
theorem verifiesInLimit_examples :
    VerifiesInLimit (fun _ => true) Set.univ ∧ ¬ VerifiesInLimit (fun _ => true) ∅ :=
  ⟨fun ω => ⟨fun _ => (eventuallySaysYes_examples ω).1, fun _ => trivial⟩,
    fun h => (h fun _ => true).2 (eventuallySaysYes_examples _).1⟩

#print axioms NonVacuity.verifiesInLimit_examples

/-- A method that verifies one hypothesis with certainty and not another. -/
theorem verifiesWithCertainty_examples :
    VerifiesWithCertainty (fun _ => true) Set.univ ∧ ¬ VerifiesWithCertainty (fun _ => true) ∅ :=
  ⟨fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩, fun h => (h fun _ => true).2 ⟨0, rfl⟩⟩

#print axioms NonVacuity.verifiesWithCertainty_examples

/-! ### Testability: each notion is true of some hypothesis and false of some -/

/-- A method verifies at most one hypothesis in the limit. -/
theorem verifiesInLimit_unique (M : Method) (H H' : Set Behaviour) (h : VerifiesInLimit M H)
    (h' : VerifiesInLimit M H') : H = H' :=
  Set.ext fun ω => (h ω).trans (h' ω).symm

#print axioms NonVacuity.verifiesInLimit_unique

/-- A method verifies at most one hypothesis with certainty. -/
theorem verifiesWithCertainty_unique (M : Method) (H H' : Set Behaviour)
    (h : VerifiesWithCertainty M H) (h' : VerifiesWithCertainty M H') : H = H' :=
  Set.ext fun ω => (h ω).trans (h' ω).symm

#print axioms NonVacuity.verifiesWithCertainty_unique

/-- There are fewer methods than hypotheses. -/
theorem no_surjection_from_methods (F : Method → Set Behaviour) : ∃ H, ∀ M, F M ≠ H := by
  by_contra hc
  push Not at hc
  exact Function.cantor_surjective (fun ω : Behaviour => F fun s => ω (Encodable.encode s)) fun H => by
    obtain ⟨M, hM⟩ := hc H
    exact ⟨fun n => M ((Encodable.decode n).getD []), by simpa using hM⟩

#print axioms NonVacuity.no_surjection_from_methods

/-- Some hypothesis is verifiable in the limit, some is not. -/
theorem verifiableInLimit_examples :
    (∃ H, ∃ M : Method, VerifiesInLimit M H) ∧ ∃ H, ¬ ∃ M : Method, VerifiesInLimit M H := by
  refine ⟨⟨_, _, verifiesInLimit_examples.1⟩, ?_⟩
  obtain ⟨H, hH⟩ := no_surjection_from_methods fun M => {ω | EventuallySaysYes M ω}
  exact ⟨H, fun ⟨M, hM⟩ => hH M (Set.ext fun ω => (hM ω).symm)⟩

#print axioms NonVacuity.verifiableInLimit_examples

/-- Some hypothesis is verifiable with certainty, some is not. -/
theorem verifiableWithCertainty_examples :
    (∃ H, ∃ M : Method, VerifiesWithCertainty M H) ∧
      ∃ H, ¬ ∃ M : Method, VerifiesWithCertainty M H := by
  refine ⟨⟨_, _, verifiesWithCertainty_examples.1⟩, ?_⟩
  obtain ⟨H, hH⟩ := no_surjection_from_methods fun M => {ω | ∃ n, M (boolPrefix ω n) = true}
  exact ⟨H, fun ⟨M, hM⟩ => hH M (Set.ext fun ω => (hM ω).symm)⟩

#print axioms NonVacuity.verifiableWithCertainty_examples

/-- Some hypothesis is effectively verifiable in the limit, some is not. -/
theorem effectivelyVerifiableInLimit_examples :
    (∃ H, EffectivelyVerifiableInLimit H) ∧ ∃ H, ¬ EffectivelyVerifiableInLimit H :=
  ⟨⟨Set.univ, _, Computable.const true, verifiesInLimit_examples.1⟩,
    exists_not_mem (S := {H | EffectivelyVerifiableInLimit H})
      (countable_of_determined VerifiesInLimit (fun _ h => h) verifiesInLimit_unique)⟩

#print axioms NonVacuity.effectivelyVerifiableInLimit_examples

/-- Some hypothesis is effectively refutable with certainty, some is not. -/
theorem effectivelyRefutableWithCertainty_examples :
    (∃ H, EffectivelyRefutableWithCertainty H) ∧ ∃ H, ¬ EffectivelyRefutableWithCertainty H :=
  ⟨⟨Set.univ, fun _ => false, Computable.const false, fun ω => by simp⟩,
    exists_not_mem (S := {H | EffectivelyRefutableWithCertainty H})
      (countable_of_determined (fun M H => VerifiesWithCertainty M {ω | ω ∉ H}) (fun _ h => h)
        fun M H H' h h' => compl_injective (verifiesWithCertainty_unique M _ _ h h'))⟩

#print axioms NonVacuity.effectivelyRefutableWithCertainty_examples

/-- Some behaviour is computable, some is not. -/
theorem K_examples : (∃ ω, ω ∈ K) ∧ ∃ ω, ω ∉ K :=
  ⟨⟨fun _ => true, Computable.const true⟩, exists_not_mem countable_computable⟩

#print axioms NonVacuity.K_examples

/-- `KK f` contains f and nothing else. -/
theorem KK_examples (f : ℕ → Bool) : f ∈ KK f ∧ (fun n => !f n) ∉ KK f :=
  ⟨fun _ => rfl, fun h => by simpa using h 0⟩

#print axioms NonVacuity.KK_examples

/-! ### Witness formats and hyperarithmetical functions -/

/-- The functional that always outputs a. -/
def constFunctional (a : ℕ) : TuringFunctional where
  run _ := some a
  computable_run := Computable.const _
  coherent _ _ _ _ _ h := h

/-- The functional that never outputs anything. -/
def emptyFunctional : TuringFunctional where
  run _ := none
  computable_run := Computable.const _
  coherent _ _ _ _ _ h := h

/-- There is a Turing functional. -/
instance : Nonempty TuringFunctional := ⟨emptyFunctional⟩

/-- A prefix with natural-number answers has the expected value. -/
theorem natPrefix_example : natPrefix (fun n => n + 5) 3 = [5, 6, 7] := by decide

#print axioms NonVacuity.natPrefix_example

/-- A witness format; an empty H is not one, a functional without outputs is not one, and a
functional with wrong outputs is not one. -/
theorem isWitnessFormat_examples :
    IsWitnessFormat (fun _ => 0) (constFunctional 0) Set.univ ∧
    ¬ IsWitnessFormat (fun _ => 0) (constFunctional 0) ∅ ∧
    ¬ IsWitnessFormat (fun _ => 0) emptyFunctional Set.univ ∧
    ¬ IsWitnessFormat (fun _ => 0) (constFunctional 1) Set.univ := by
  refine ⟨⟨⟨fun _ => 0, trivial⟩, fun _ _ _ => ⟨0, rfl⟩⟩, fun h => Set.not_nonempty_empty h.1,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := h.2 (fun _ => 0) trivial 0
    simp [emptyFunctional] at hk
  · obtain ⟨k, hk⟩ := h.2 (fun _ => 0) trivial 0
    simp [constFunctional] at hk

#print axioms NonVacuity.isWitnessFormat_examples

/-- A method refutes at most one hypothesis about natural-number behaviours. -/
theorem refutesNat_unique (M : NatMethod) (H H' : Set NatBehaviour)
    (h : ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true)
    (h' : ∀ y, y ∉ H' ↔ ∃ n, M (natPrefix y n) = true) : H = H' :=
  Set.ext fun y => not_iff_not.1 ((h y).trans (h' y).symm)

#print axioms NonVacuity.refutesNat_unique

/-- Some H is effectively refutable with certainty, some is not (natural-number answers). -/
theorem effectivelyRefutableNat_examples :
    (∃ H, EffectivelyRefutableNatWithCertainty H) ∧
      ∃ H, ¬ EffectivelyRefutableNatWithCertainty H :=
  ⟨⟨Set.univ, fun _ => false, Computable.const false, fun ω => by simp⟩,
    exists_not_mem (S := {H | EffectivelyRefutableNatWithCertainty H})
      (countable_of_determined _ (fun _ h => h) refutesNat_unique)⟩

#print axioms NonVacuity.effectivelyRefutableNat_examples

/-- Only countably many sets are Σ¹₁. -/
theorem countable_sigma11 {α : Type} [Primcodable α] : {A : Set α | Sigma11Definable A}.Countable :=
  countable_of_determined _ (fun _ h => h) fun _ _ _ h h' => Set.ext fun a => (h a).trans (h' a).symm

#print axioms NonVacuity.countable_sigma11

/-- Computable sets are Σ¹₁. -/
theorem sigma11_of_computable {α : Type} [Primcodable α] {A : Set α} (c : α → Bool)
    (hc : Computable c) (hA : ∀ a, a ∈ A ↔ c a = true) : Sigma11Definable A :=
  ⟨fun p => c p.1, hc.comp Computable.fst, fun a => (hA a).trans
    ⟨fun h => ⟨fun _ => 0, fun _ => h⟩, fun ⟨_, h⟩ => h 0⟩⟩

#print axioms NonVacuity.sigma11_of_computable

/-- Some set of numbers is Σ¹₁, some is not; the same for Δ¹₁. -/
theorem sigma11_delta11_examples :
    (∃ A : Set ℕ, Sigma11Definable A) ∧ (∃ A : Set ℕ, ¬ Sigma11Definable A) ∧
    (∃ A : Set ℕ, Delta11Definable A) ∧ ∃ A : Set ℕ, ¬ Delta11Definable A := by
  have h1 : Sigma11Definable (Set.univ : Set ℕ) :=
    sigma11_of_computable (fun _ => true) (Computable.const true) (by simp)
  have h2 : Sigma11Definable (Set.univᶜ : Set ℕ) :=
    sigma11_of_computable (fun _ => false) (Computable.const false) (by simp)
  obtain ⟨A, hA⟩ := exists_not_mem (countable_sigma11 (α := ℕ))
  exact ⟨⟨_, h1⟩, ⟨A, hA⟩, ⟨_, h1, h2⟩, ⟨A, fun h => hA h.1⟩⟩

#print axioms NonVacuity.sigma11_delta11_examples

/-- Some function is hyperarithmetical, some is not. -/
theorem hyperarithmetical_examples :
    (∃ f, Hyperarithmetical f) ∧ ∃ f, ¬ Hyperarithmetical f := by
  constructor
  · have hc : Computable fun p : ℕ × ℕ => p.2 == 0 :=
      (Primrec.beq.comp Primrec.snd (Primrec.const 0)).to_comp
    exact ⟨fun _ => 0, sigma11_of_computable _ hc fun p => by
        rw [beq_iff_eq]; exact eq_comm,
      sigma11_of_computable _ (Primrec.not.to_comp.comp hc) fun p => by
        rw [Bool.not_eq_true', beq_eq_false_iff_ne]; exact not_congr eq_comm⟩
  · refine exists_not_mem (S := {f | Hyperarithmetical f}) (Set.MapsTo.countable_of_injOn
      (f := fun f : ℕ → ℕ => {p : ℕ × ℕ | f p.1 = p.2}) (fun _ h => h.1) ?_ countable_sigma11)
    intro f _ g _ h
    funext n
    exact ((Set.ext_iff.1 h (n, f n)).1 rfl).symm

#print axioms NonVacuity.hyperarithmetical_examples

/-- Some function has a witness format with an effectively refutable H, some has none. -/
theorem hasWitnessFormat_examples :
    (∃ f, HasEffectivelyRefutableWitnessFormat f) ∧
      ∃ f, ¬ HasEffectivelyRefutableWitnessFormat f := by
  refine ⟨⟨fun _ => 0, constFunctional 0, Set.univ, isWitnessFormat_examples.1, fun _ => false,
    Computable.const false, fun ω => by simp⟩, ?_⟩
  -- the pair of the functional and the refuting method determines the function
  refine exists_not_mem (S := {f | HasEffectivelyRefutableWitnessFormat f}) ?_
  choose! Φ H h using fun f (hf : f ∈ {f | HasEffectivelyRefutableWitnessFormat f}) => hf
  choose! M hM using fun f hf => (h f hf).2
  refine Set.MapsTo.countable_of_injOn (f := fun f => ((Φ f).run, M f))
    (t := {g | Computable g} ×ˢ {g | Computable g})
    (fun f hf => ⟨(Φ f).computable_run, (hM f hf).1⟩) ?_
    (countable_computable.prod countable_computable)
  intro f hf g hg hfg
  obtain ⟨h1, h2⟩ := Prod.mk.inj hfg
  have hH : H f = H g := refutesNat_unique (M f) _ _ (hM f hf).2 (h2 ▸ (hM g hg).2)
  obtain ⟨y, hy⟩ := (h f hf).1.1
  funext n
  obtain ⟨k, hk⟩ := (h f hf).1.2 y hy n
  obtain ⟨l, hl⟩ := (h g hg).1.2 y (hH ▸ hy) n
  rw [← h1] at hl
  have mono : ∀ {i j}, i ≤ j → ∃ u, natPrefix y j = natPrefix y i ++ u := fun {i j} hij =>
    ⟨(natPrefix y j).drop i, by
      have : natPrefix y i = (natPrefix y j).take i := by
        simp [natPrefix, ← List.map_take, List.take_range, min_eq_left hij]
      rw [this, List.take_append_drop]⟩
  have e1 := (Φ f).coherent _ _ _ _ (mono (le_max_left k l)) hk
  have e2 := (Φ f).coherent _ _ _ _ (mono (le_max_right k l)) hl
  exact Option.some.inj (e1.symm.trans e2)

#print axioms NonVacuity.hasWitnessFormat_examples

/-! ### Games and unguessable inputs -/

/-- The history has the expected value. -/
theorem questionHistory_example : questionHistory (fun n => n) 3 = [0, 1, 2] := by decide

#print axioms NonVacuity.questionHistory_example

/-- An unguessable input exists: the n-th question is the guess of the n-th computable rule. -/
theorem exists_unguessable : ∃ z : ℕ → Bool × Bool, Unguessable z := by
  obtain ⟨g, hg⟩ := (countable_computable (α := List (Bool × Bool)) (β := Bool × Bool)).exists_eq_range
    ⟨fun _ => (true, true), Computable.const _⟩
  -- the list of the first n questions, built from the rules
  let h : ℕ → List (Bool × Bool) := fun n => Nat.rec [] (fun k l => l ++ [g k l]) n
  refine ⟨fun n => g n (h n), fun r hr => ?_⟩
  have hh : ∀ n, questionHistory (fun n => g n (h n)) n = h n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have : questionHistory (fun n => g n (h n)) (n + 1) =
          questionHistory (fun n => g n (h n)) n ++ [g n (h n)] := by
        simp [questionHistory, List.range_succ]
      rw [this, ih]
  obtain ⟨n, rfl⟩ : r ∈ Set.range g := hg ▸ hr
  exact ⟨n, by rw [hh]⟩

#print axioms NonVacuity.exists_unguessable

/-- A constant input is not unguessable: a rule that always says something else is never right. -/
theorem constant_not_unguessable : ¬ Unguessable fun _ : ℕ => (false, false) := fun h => by
  obtain ⟨n, hn⟩ := h (fun _ => (true, true)) (Computable.const _)
  simp at hn

#print axioms NonVacuity.constant_not_unguessable

/-- The CHSH game and the GHZ game can be won and lost with the same table. -/
theorem games_examples :
    chshGame (fun _ _ => false) (false, false) = true ∧
    chshGame (fun _ _ => false) (true, true) = false ∧
    ghzGame (fun _ _ => false) (false, false) = true ∧
    ghzGame (fun _ _ => false) (true, true) = false := by
  decide

#print axioms NonVacuity.games_examples

/-- The question profiles and the exclusive or have the expected values. -/
theorem profiles_examples :
    boolXor true false = true ∧ boolXor true true = false ∧
    (chshQuestionProfile (true, false) 0 = true ∧ chshQuestionProfile (true, false) 1 = false) ∧
    ghzQuestionProfile (true, true) 0 = true ∧ ghzQuestionProfile (true, true) 1 = true ∧
    ghzQuestionProfile (true, true) 2 = false := by
  decide

#print axioms NonVacuity.profiles_examples

/-- The same local model wins every round of CHSH on one input and not on another. -/
theorem winsEveryRound_examples :
    WinsEveryRound chshGame (fun _ => (false, false)) (fun _ _ _ => false) ∧
    ¬ WinsEveryRound chshGame (fun _ => (true, true)) (fun _ _ _ => false) :=
  ⟨fun _ => games_examples.1, fun h => Bool.false_ne_true (games_examples.2.1.symm.trans (h 0))⟩

#print axioms NonVacuity.winsEveryRound_examples

/-- Each GHZ device sees its own earlier questions; the third sees x ⊕ y. -/
theorem ghzDeviceHistory_example :
    ghzDeviceHistory (fun _ => (true, true)) 0 2 = [true, true] ∧
    ghzDeviceHistory (fun _ => (true, true)) 2 2 = [false, false] := by
  decide

#print axioms NonVacuity.ghzDeviceHistory_example

/-- The same three devices win every round of GHZ on one input and not on another. -/
theorem ghzDevicesWin_examples :
    GHZDevicesWinEveryRound (fun _ _ _ => false) (fun _ => (false, false)) ∧
    ¬ GHZDevicesWinEveryRound (fun _ _ _ => false) (fun _ => (true, true)) :=
  ⟨fun _ => rfl, fun h => absurd (h 0) (by decide)⟩

#print axioms NonVacuity.ghzDevicesWin_examples

/-! ### Judges with coins -/

/-- The fair coin measure exists; the zero measure is not one. -/
theorem fairCoin_examples :
    (∃ μ, IsFairCoinMeasure μ) ∧ ¬ IsFairCoinMeasure 0 := by
  constructor
  · let β : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
    have hβ : ∀ b, β {b} = 2⁻¹ := fun b => by
      simp [β]
    have : IsProbabilityMeasure β := ⟨by
      simp [β, Measure.count_apply_finite, ENNReal.inv_mul_cancel]⟩
    refine ⟨Measure.infinitePi fun _ : ℕ => β, inferInstance, fun s => ?_⟩
    have hs : {r : Behaviour | boolPrefix r s.length = s} =
        Set.pi (Finset.range s.length : Set ℕ) fun i => {s.getD i false} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro h i hi
        have := congrArg (fun l => l.getD i false) h
        simpa [boolPrefix, hi] using this
      · intro h
        refine List.ext_getElem (by simp [boolPrefix]) fun i h1 h2 => ?_
        simpa [boolPrefix, h2] using h i h2
    rw [hs, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    simp [hβ, ENNReal.inv_pow]
  · intro h
    simpa using h.1.measure_univ

#print axioms NonVacuity.fairCoin_examples

/-- The judge that asks question 0 and always gives the verdict `v s`. -/
def judge (v : List Bool → Bool) : RandomizedMethod where
  question _ _ := 0
  question_event _ _ := MeasurableSet.const _
  verdict s _ := v s
  verdict_event _ _ := MeasurableSet.const _

/-- The event of settling on yes can be everything and can be empty. -/
theorem settledYesEvent_examples (ω : Behaviour) :
    SettledYesEvent (judge fun _ => true) ω = Set.univ ∧
      SettledYesEvent (judge fun _ => false) ω = ∅ :=
  ⟨Set.eq_univ_of_forall fun _ => ⟨0, fun _ _ => rfl⟩,
    Set.eq_empty_of_forall_notMem fun _ ⟨N, h⟩ => Bool.false_ne_true (h N le_rfl)⟩

#print axioms NonVacuity.settledYesEvent_examples

/-- The probability of yes takes the values 1 and 0. -/
theorem probabilityOfYes_examples (μ : Measure Behaviour) (h : IsFairCoinMeasure μ)
    (ω : Behaviour) :
    ProbabilityOfYes μ (judge fun _ => true) ω = 1 ∧
      ProbabilityOfYes μ (judge fun _ => false) ω = 0 := by
  have := h.1
  simp [ProbabilityOfYes, settledYesEvent_examples]

#print axioms NonVacuity.probabilityOfYes_examples

/-- Some judge is computable, some is not. -/
theorem computableRandomizedMethod_examples :
    (∃ J, ComputableRandomizedMethod J) ∧ ∃ J, ¬ ComputableRandomizedMethod J := by
  constructor
  · exact ⟨judge fun _ => true, fun _ => some 0, fun _ => some true, Computable.const _,
      Computable.const _, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ => ⟨0, rfl⟩,
      fun _ _ => ⟨0, rfl⟩⟩
  · -- the procedure for the verdicts determines the function f
    have hS : {f : ℕ → Bool |
        ComputableRandomizedMethod (judge fun s => f s.length)}.Countable := by
      refine countable_of_determined (fun (v : List Bool × List Bool → Option Bool) f =>
          (∀ s u v' b, (∃ w, v' = u ++ w) → v (s, u) = some b → v (s, v') = some b) ∧
          ∀ s r, ∃ k, v (s, boolPrefix r k) = some (f s.length))
        (fun f ⟨_, v, _, hv, _, h1, _, h2⟩ => ⟨v, hv, h1, h2⟩) ?_
      intro v f g ⟨h1, h2⟩ ⟨_, h3⟩
      funext n
      obtain ⟨k, hk⟩ := h2 (List.replicate n true) fun _ => true
      obtain ⟨l, hl⟩ := h3 (List.replicate n true) fun _ => true
      have hrep : ∀ m, boolPrefix (fun _ => true) m = List.replicate m true := fun m => by
        simp [boolPrefix, List.map_const']
      rw [hrep] at hk hl
      have mono : ∀ {i j}, i ≤ j → ∃ u, List.replicate j true = List.replicate i true ++ u :=
        fun {i j} hij => ⟨List.replicate (j - i) true, by
          rw [List.replicate_append_replicate, Nat.add_sub_cancel' hij]⟩
      have e1 := h1 _ _ _ _ (mono (le_max_left k l)) hk
      have e2 := h1 _ _ _ _ (mono (le_max_right k l)) hl
      simpa using e1.symm.trans e2
    obtain ⟨f, hf⟩ := exists_not_mem hS
    exact ⟨_, hf⟩

#print axioms NonVacuity.computableRandomizedMethod_examples

end NonVacuity
