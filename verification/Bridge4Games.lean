import Bridge4

/-!
# Bridges for the fourth file of part two: games, winning rates and random questions

Every notion of `Challenge4.lean` is related to the notion of the repository. Two things need an
argument. A guessing rule of the specification maps the past to a *set of questions*, as one object
(`Computable g` with values in `Question → Bool`), and that of the repository is a function of two
arguments (`computable_curry_iff`). And the law of the questions is given in the specification by the
probabilities of the initial segments on *some* σ-algebra in which these are measurable, and in the
repository it is the product measure (`iid_law`).
-/

open MeasureTheory Filter
open scoped ENNReal

namespace Bridge4

open Describability Describability.Interactive

/-! ### Functions with a finite domain as values -/

/-- A map into the functions on a finite type is computable iff it is computable as a function of
two arguments. -/
theorem computable_curry_iff {α Q B : Type} [Primcodable α] [Primcodable Q] [Primcodable B]
    [Finite Q] [Finite B] [Primcodable (Q → B)] (g : α → Q → B) :
    Computable g ↔ Computable₂ g := by
  constructor
  · intro h
    exact ((Primrec.dom_finite fun p : (Q → B) × Q => p.1 p.2).to_comp).comp
      ((h.comp Computable.fst).pair Computable.snd)
  · intro h
    classical
    have := Fintype.ofFinite Q
    -- the list of the values determines the function, and there are finitely many functions
    let e := Finite.equivFin Q
    have hl : Computable fun a => (List.ofFn fun i => g a (e.symm i) : List B) :=
      Computable.list_ofFn fun i => h.comp Computable.id (Computable.const _)
    by_cases hB : Nonempty (Q → B)
    · let d : List B → Q → B := fun l =>
        if hl : ∃ f : Q → B, (List.ofFn fun i => f (e.symm i)) = l then hl.choose else hB.some
      have hd : ∀ f : Q → B, d (List.ofFn fun i => f (e.symm i)) = f := fun f => by
        have hx : ∃ f' : Q → B, (List.ofFn fun i => f' (e.symm i)) = List.ofFn fun i => f (e.symm i) :=
          ⟨f, rfl⟩
        have h2 := List.ofFn_injective hx.choose_spec
        simp only [d, dite_eq_left hx]
        funext q
        simpa using congrFun h2 (e q)
      have hdc : Primrec d := by
        -- `d` differs from a constant on finitely many lists only
        have hfin : ({l : List B | ∃ f : Q → B, (List.ofFn fun i => f (e.symm i)) = l}).Finite :=
          (Set.finite_range fun f : Q → B => List.ofFn fun i => f (e.symm i))
        have key : ∀ s : Finset (List B), Primrec fun l => if l ∈ s then d l else hB.some := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using Primrec.const _
          | insert a s ha ih =>
            refine ((Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const a)) (Primrec.const (d a))
              ih)).of_eq fun l => ?_
            by_cases h : l = a
            · simp [h]
            · simp [h]
        refine (key hfin.toFinset).of_eq fun l => ?_
        by_cases h : ∃ f : Q → B, (List.ofFn fun i => f (e.symm i)) = l
        · rw [ite_eq_left (by simpa using h)]
        · rw [ite_eq_right (by simpa using h)]
          simp only [d, dite_eq_right h]
      exact (hdc.to_comp.comp hl).of_eq fun a => hd (g a)
    · have : IsEmpty α := ⟨fun a => hB ⟨g a⟩⟩
      exact (Computable.of_eq (f := fun a : α => (this.elim a : Q → B)) (by
        exact Partrec.of_eq (Partrec.none) fun a => this.elim a) fun a => this.elim a)

#print axioms Bridge4.computable_curry_iff

/-! ### Methods for question sequences -/

/-- The three names of the specification for an initial segment of the questions. -/
theorem questionSeqPrefix_eq {Question : Type} (z : ℕ → Question) (n : ℕ) :
    questionSeqPrefix z n = prefN z n := Bridge.map_range_eq z n

#print axioms Bridge4.questionSeqPrefix_eq

/-- Verifiable in the limit, for question sequences. -/
theorem verifiableInLimit_iff {Question : Type} (H : Set (ℕ → Question)) :
    (∃ M : QuestionMethod Question, QuestionVerifiesInLimit M H) ↔ LimitVerifiableN H := by
  simp only [QuestionVerifiesInLimit, QuestionEventuallyYes, questionSeqPrefix_eq, LimitVerifiableN,
    ge_iff_le]

#print axioms Bridge4.verifiableInLimit_iff

/-- Verifiable with certainty, for question sequences. -/
theorem verifiableWithCertainty_iff {Question : Type} (H : Set (ℕ → Question)) :
    (∃ M : QuestionMethod Question, QuestionVerifiesWithCertainty M H) ↔ SurelyVerifiableN H := by
  simp only [QuestionVerifiesWithCertainty, questionSeqPrefix_eq, SurelyVerifiableN]

#print axioms Bridge4.verifiableWithCertainty_iff

/-- Verifiable in the limit, for yes/no behaviours. -/
theorem behaviour_verifiableInLimit_iff (H : Set Behaviour) :
    (∃ M : Method, VerifiesInLimit M H) ↔ LimitVerifiableN H := by
  simp only [VerifiesInLimit, EventuallySaysYes, Bridge.boolPrefix_eq_prefN, LimitVerifiableN,
    ge_iff_le]

#print axioms Bridge4.behaviour_verifiableInLimit_iff

/-- Verifiable with certainty, for yes/no behaviours. -/
theorem behaviour_verifiableWithCertainty_iff (H : Set Behaviour) :
    (∃ M : Method, VerifiesWithCertainty M H) ↔ SurelyVerifiableN H := by
  simp only [VerifiesWithCertainty, Bridge.boolPrefix_eq_prefN, SurelyVerifiableN]

#print axioms Bridge4.behaviour_verifiableWithCertainty_iff

/-- Effectively verifiable in the limit, for yes/no behaviours. -/
theorem behaviour_effectivelyVerifiableInLimit_iff (H : Set Behaviour) :
    EffectivelyVerifiableInLimit H ↔ EffLimitVerifiableN H := by
  simp only [EffectivelyVerifiableInLimit, VerifiesInLimit, EventuallySaysYes,
    Bridge.boolPrefix_eq_prefN, EffLimitVerifiableN, ge_iff_le]

#print axioms Bridge4.behaviour_effectivelyVerifiableInLimit_iff

/-- What is verifiable with certainty is verifiable in the limit: say yes as soon as the method has
said yes once. -/
theorem limit_of_surely {α : Type} {H : Set (ℕ → α)} (h : SurelyVerifiableN H) :
    LimitVerifiableN H := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun l => decide (∃ k ≤ l.length, M (l.take k) = true), fun y => (hM y).trans ?_⟩
  simp only [decide_eq_true_eq, length_prefN]
  have ht : ∀ {k t}, k ≤ t → (prefN y t).take k = prefN y k := fun {k t} hk =>
    List.ext_getElem (by simp [hk]) fun i h1 h2 => by simp [prefN]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun t hnt => ⟨n, hnt, by rwa [ht hnt]⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk, hy⟩ := hs s le_rfl
    exact ⟨k, by rwa [ht hk] at hy⟩

#print axioms Bridge4.limit_of_surely

/-- What is refutable with certainty is verifiable in the limit: say yes as long as the method has
not refuted. -/
theorem limit_of_surely_compl {α : Type} {H : Set (ℕ → α)} (h : SurelyVerifiableN Hᶜ) :
    LimitVerifiableN H := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun l => decide (∀ k ≤ l.length, M (l.take k) = false), fun y => ?_⟩
  simp only [decide_eq_true_eq, length_prefN]
  have ht : ∀ {k t}, k ≤ t → (prefN y t).take k = prefN y k := fun {k t} hk =>
    List.ext_getElem (by simp [hk]) fun i h1 h2 => by simp [prefN]
  have h1 : y ∈ H ↔ ∀ n, M (prefN y n) = false := by
    have := not_congr (hM y)
    simpa using this
  rw [h1]
  constructor
  · intro h
    exact ⟨0, fun t _ k hk => by rw [ht hk]; exact h k⟩
  · rintro ⟨s, hs⟩ n
    have := hs (max s n) (le_max_left _ _) n (le_max_right _ _)
    rwa [ht (le_max_right _ _)] at this

#print axioms Bridge4.limit_of_surely_compl

/-! ### The classical value and the winning rates -/

/-- The classical value of the specification, a supremum over the tables, is the repository's. -/
theorem classicalValue_eq {d : ℕ} {Q A Question : Type}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype Question]
    (G : Game d Q A Question) (ν : Question → ℝ) :
    ClassicalValue G ν = Bell.value (Bridge.toGame G) ν := by
  rw [ClassicalValue, Bell.value, iSup]
  congr 1
  ext p
  exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩

#print axioms Bridge4.classicalValue_eq

/-- The fraction of wins in the first n rounds. -/
theorem observedWinningRate_eq (w : Behaviour) :
    ObservedWinningRate w = Bell.rate (fun b : Bool => b) w := by
  funext n
  rw [ObservedWinningRate, Bell.rate, Bell.hits, Finset.sum_boole]
  split_ifs with h
  · simp [h]
  · rfl

#print axioms Bridge4.observedWinningRate_eq

/-- The upper limit of the winning rate. -/
theorem observedUpper_eq (w : Behaviour) :
    ObservedUpperWinningRate w = limsup (Bell.rate (fun b : Bool => b) w) atTop := by
  rw [ObservedUpperWinningRate, limsup_eq, ← observedWinningRate_eq]
  simp only [eventually_atTop]

#print axioms Bridge4.observedUpper_eq

/-- The lower limit of the winning rate. -/
theorem observedLower_eq (w : Behaviour) :
    ObservedLowerWinningRate w = liminf (Bell.rate (fun b : Bool => b) w) atTop := by
  rw [ObservedLowerWinningRate, liminf_eq, ← observedWinningRate_eq]
  simp only [eventually_atTop]

#print axioms Bridge4.observedLower_eq

/-- The winning rate of a local model. -/
theorem winningRate_eq {d : ℕ} {Q A Question : Type} (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) :
    WinningRate G z M = Bell.winRate (Bridge.toGame G) M z := by
  funext n
  rw [WinningRate, observedWinningRate_eq, Bell.rate, Bell.winRate, Bell.hits, Bell.hits]
  simp only [ModelWinningBehaviour, Bridge.spec_questionHistory_eq, Bridge.toGame]
  rfl

#print axioms Bridge4.winningRate_eq

/-- The upper limit of the winning rate of a local model. -/
theorem upperWinningRate_eq {d : ℕ} {Q A Question : Type} (G : Game d Q A Question)
    (z : ℕ → Question) (M : LocalModel d Q A Question) :
    UpperWinningRate G z M = limsup (Bell.winRate (Bridge.toGame G) M z) atTop := by
  rw [UpperWinningRate, observedUpper_eq, ← winningRate_eq]
  congr 1
  funext n
  rw [WinningRate, observedWinningRate_eq]

#print axioms Bridge4.upperWinningRate_eq

/-! ### Stochastic question sequences -/

/-- The expected number of hits. -/
theorem expectedHits_eq {Question : Type} [Fintype Question] (ν : Question → ℝ)
    (g : QuestionGuessingRule Question) (z : ℕ → Question) (n : ℕ) :
    ExpectedHits ν g z n = Bell.expected ν g z n := by
  simp only [ExpectedHits, Bell.expected, Bell.weight, questionSeqPrefix_eq]

#print axioms Bridge4.expectedHits_eq

/-- The number of hits. -/
theorem actualHits_eq {Question : Type} (g : QuestionGuessingRule Question) (z : ℕ → Question)
    (n : ℕ) : ActualHits g z n = Bell.hits g z n := by
  simp only [ActualHits, Bell.hits, questionSeqPrefix_eq]

#print axioms Bridge4.actualHits_eq

/-- ν-stochastic question sequences. -/
theorem nuStochastic_iff {Question : Type} [Fintype Question] [DecidableEq Question]
    [Primcodable Question] (z : ℕ → Question) (ν : Question → ℝ) :
    NuStochastic z ν ↔ Bell.Stochastic ν z := by
  simp only [NuStochastic, Bell.Stochastic, computable_curry_iff, expectedHits_eq, actualHits_eq,
    eventually_atTop, gt_iff_lt, sub_le_comm]

#print axioms Bridge4.nuStochastic_iff

end Bridge4
