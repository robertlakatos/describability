import Describability.MachineSide
import Describability.Bell
import Describability.Thm14Converse

/-!
# The bridge between the specification and the repository

The definitions in the first part are copied word for word from `Challenge.lean`, because a module
that contains the theorems `spec_…` of the solution cannot import the module that states them.
`lake comparator` checks that they are the same: it compares every constant on which a specified
statement depends. The second part (namespace `Bridge`) proves for each definition that it agrees
with the notion of the repository.
-/

open MeasureTheory
open scoped ENNReal
/-- Technical addition (Claude Code, not the author of the specification): functions from a finite
type have a `Primcodable` instance, needed to state `Computable` for answer tables. -/
noncomputable instance primcodableFinArrow {α β : Type} [Fintype α] [DecidableEq α]
    [Primcodable β] : Primcodable (α → β) :=
  Primcodable.ofEquiv (Fin (Fintype.card α) → β) ((Fintype.equivFin α).arrowCongr (Equiv.refl β))

/-- “A behaviour is a sequence ω ∈ {0,1}^ℕ.” (Appendix A.1) -/
abbrev Behaviour := ℕ → Bool

/-- “A behaviour has finite initial segments ω↾n.” (Appendix A.1) -/
def boolPrefix (ω : Behaviour) (n : ℕ) : List Bool :=
  (List.range n).map ω

/-- “A method (M) assigns a verdict to every finite initial segment.” (Appendix A.3) -/
abbrev Method := List Bool → Bool

/-- “A method says ‘yes’ from some point on.” (Appendix A.3) -/
def EventuallySaysYes (M : Method) (ω : Behaviour) : Prop :=
  ∃ N, ∀ n, N ≤ n → M (boolPrefix ω n) = true

/-- “A hypothesis H is verifiable in the limit if ω ∈ H exactly when M says ‘yes’ from some point on.” (Appendix A.3) -/
def VerifiesInLimit (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ EventuallySaysYes M ω

/-- “A hypothesis H is verifiable with certainty if a method says ‘yes’ after finitely many steps exactly when ω ∈ H.” (Appendix A.3) -/
def VerifiesWithCertainty (M : Method) (H : Set Behaviour) : Prop :=
  ∀ ω, ω ∈ H ↔ ∃ n, M (boolPrefix ω n) = true

/-- “If M must be computable, the testability is effective.” (Appendix A.3) -/
def EffectivelyVerifiableInLimit (H : Set Behaviour) : Prop :=
  ∃ M : Method, Computable M ∧ VerifiesInLimit M H

/-- “Refutable with certainty if its complement is verifiable with certainty.” (Appendix A.3) -/
def EffectivelyRefutableWithCertainty (H : Set Behaviour) : Prop :=
  ∃ M : Method, Computable M ∧
    VerifiesWithCertainty M {ω : Behaviour | ω ∉ H}

/-- “Computable behaviour: there is a program that prints exactly ω.” (Appendix A.1) -/
def K : Set Behaviour := {ω | Computable ω}

/-- “For a fixed non-computable function f, ω gives the correct value of f on every question.” (Appendix A.1) -/
def KK (f : ℕ → Bool) : Set Behaviour := {ω | ∀ n, ω n = f n}

/-- “A behaviour is a sequence y ∈ ℕ^ℕ that encodes the answers and the witnesses.” (Appendix B.13) -/
abbrev NatBehaviour := ℕ → ℕ

/-- “The first n entries of a natural-number behaviour.” (Appendix B.13) -/
def natPrefix (y : NatBehaviour) (n : ℕ) : List ℕ :=
  (List.range n).map y

/-- “A witness format uses a Turing functional Φ.” (Appendix B.13) -/
structure TuringFunctional where
  run : List ℕ × ℕ → Option ℕ
  computable_run : Computable run
  coherent : ∀ (s t : List ℕ) (n a : ℕ),
    (∃ u, t = s ++ u) → run (s, n) = some a → run (t, n) = some a

/-- “For every y ∈ H, Φʸ is total and Φʸ = f.” (Appendix B.13) -/
def IsWitnessFormat (f : ℕ → ℕ) (Φ : TuringFunctional)
    (H : Set NatBehaviour) : Prop :=
  H.Nonempty ∧ ∀ y, y ∈ H → ∀ n, ∃ k,
    Φ.run (natPrefix y k, n) = some (f n)

/-- “A method assigns a verdict to every finite initial segment.” (Appendix B.13, natural-number answer behaviours) -/
abbrev NatMethod := List ℕ → Bool

/-- “The set of branches of a computable tree is effectively refutable with certainty.” (Appendix B.13) -/
def EffectivelyRefutableNatWithCertainty (H : Set NatBehaviour) : Prop :=
  ∃ M : NatMethod, Computable M ∧
    ∀ y, y ∉ H ↔ ∃ n, M (natPrefix y n) = true

/-- “A Σ¹₁ set is the projection of the branches of a computable tree on finite natural-number sequences.” (Appendix A.5) -/
def Sigma11Definable {α : Type} [Primcodable α] (A : Set α) : Prop :=
  ∃ T : α × List ℕ → Bool, Computable T ∧
    ∀ a, a ∈ A ↔ ∃ x : NatBehaviour,
      ∀ n, T (a, natPrefix x n) = true

/-- “The hyperarithmetical properties are exactly the Δ¹₁ properties.” (Appendix A.5) -/
def Delta11Definable {α : Type} [Primcodable α] (A : Set α) : Prop :=
  Sigma11Definable A ∧ Sigma11Definable (Aᶜ)

/-- “A function is hyperarithmetical.” (Appendix A.5; Suslin–Kleene characterization applied to the graph of a function) -/
def Hyperarithmetical (f : ℕ → ℕ) : Prop :=
  Delta11Definable {p : ℕ × ℕ | f p.1 = p.2}

/-- “The function f has a witness format in which H is effectively refutable with certainty.” (Theorem 14, §B.14) -/
def HasEffectivelyRefutableWitnessFormat (f : ℕ → ℕ) : Prop :=
  ∃ (Φ : TuringFunctional) (H : Set NatBehaviour),
    IsWitnessFormat f Φ H ∧ EffectivelyRefutableNatWithCertainty H

/-- “A question profile gives each device its own question.” (Appendix A.7) -/
abbrev QuestionProfile (d : ℕ) (Q : Type) := Fin d → Q

/-- “An answer table gives every device's answer to each of its possible own questions.” (Appendix A.7) -/
abbrev AnswerTable (d : ℕ) (Q A : Type) := Fin d → Q → A

/-- “A game says which table wins on which question.” (Appendix A.7) -/
abbrev Game (d : ℕ) (Q A Question : Type) :=
  AnswerTable d Q A → Question → Bool

/-- “In every round the local model fixes an answer table on the basis of the earlier questions.” (Appendix A.7) -/
abbrev LocalModel (d : ℕ) (Q A Question : Type) :=
  List Question → AnswerTable d Q A

/-- “The earlier questions form the transcript so far.” (Appendix A.7) -/
def questionHistory {Question : Type} (z : ℕ → Question) (n : ℕ) : List Question :=
  (List.range n).map z

/-- “The question sequence z is unguessable if every computable guessing rule is right at least once.” (Appendix A.7) -/
def Unguessable {Question : Type} [Primcodable Question]
    (z : ℕ → Question) : Prop :=
  ∀ g : List Question → Question, Computable g →
    ∃ n, g (questionHistory z n) = z n

/-- “A local model wins every round on z.” (Theorem 19, §B.19) -/
def WinsEveryRound {d : ℕ} {Q A Question : Type}
    (G : Game d Q A Question) (z : ℕ → Question)
    (M : LocalModel d Q A Question) : Prop :=
  ∀ n, G (M (questionHistory z n)) (z n) = true

/-- “In the GHZ game this is also true of three separate devices: they cannot all be machines.” (Theorem 19(a), §B.19) -/
abbrev GHZDevice := List Bool → Bool → Bool

/-- “The three separated devices each give an answer to their own question.” (Appendix A.7, GHZ game) -/
abbrev GHZDevices := Fin 3 → GHZDevice

/-- “The GHZ questions are x, y and x ⊕ y.” (Appendix A.7) -/
def boolXor (a b : Bool) : Bool := if a then !b else b

/-- “The GHZ questions are x, y and x ⊕ y.” (Appendix A.7) -/
def ghzQuestionProfile (q : Bool × Bool) : QuestionProfile 3 Bool :=
  fun i => if i.val = 0 then q.1 else if i.val = 1 then q.2 else boolXor q.1 q.2

/-- “The CHSH devices receive questions x and y.” (Appendix A.7) -/
def chshQuestionProfile (q : Bool × Bool) : QuestionProfile 2 Bool :=
  fun i => if i.val = 0 then q.1 else q.2

/-- “In CHSH they win if a ⊕ b = x ∧ y.” (Appendix A.7) -/
def chshGame (t : AnswerTable 2 Bool Bool) (q : Bool × Bool) : Bool :=
  decide (boolXor (t 0 q.1) (t 1 q.2) = (q.1 && q.2))

/-- “In GHZ they win if a ⊕ b ⊕ c = x ∨ y.” (Appendix A.7) -/
def ghzGame (t : AnswerTable 3 Bool Bool) (q : Bool × Bool) : Bool :=
  decide (boolXor (boolXor (t 0 q.1) (t 1 q.2))
    (t 2 (boolXor q.1 q.2)) = (q.1 || q.2))

/-- “In the GHZ game three separate devices cannot all be machines.” (Theorem 19(a), §B.19) -/
def ghzDeviceHistory (z : ℕ → Bool × Bool) (i : Fin 3) (n : ℕ) : List Bool :=
  (List.range n).map (fun k => ghzQuestionProfile (z k) i)

/-- “Three separate devices that win every round in GHZ.” (Theorem 19(a), §B.19; each device's answer uses only its own question history and current question) -/
def GHZDevicesWinEveryRound (D : GHZDevices) (z : ℕ → Bool × Bool) : Prop :=
  ∀ n,
    boolXor
      (boolXor (D 0 (ghzDeviceHistory z 0 n) (z n).1)
        (D 1 (ghzDeviceHistory z 1 n) (z n).2))
      (D 2 (ghzDeviceHistory z 2 n) (boolXor (z n).1 (z n).2)) =
        ((z n).1 || (z n).2)

/-- “Besides the answers so far, the judge also reads an infinite sequence of fair coin tosses.” (Appendix A.6) -/
structure RandomizedMethod where
  question : List Bool → Behaviour → ℕ
  question_event : ∀ s q, MeasurableSet {r : Behaviour | question s r = q}
  verdict : List Bool → Behaviour → Bool
  verdict_event : ∀ s b, MeasurableSet {r : Behaviour | verdict s r = b}

/-- “The law of the fair coin assigns probability 2⁻ⁿ to each length-n cylinder.” (Appendix A.6) -/
def IsFairCoinMeasure (μ : MeasureTheory.Measure Behaviour) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    ∀ s : List Bool,
      μ {r : Behaviour | boolPrefix r s.length = s} =
        ((2 : ℝ≥0∞) ^ s.length)⁻¹

/-- “Pω is the probability that for respondent ω the judge finally settles on yes.” (Appendix A.6) -/
def SettledYesEvent (J : RandomizedMethod) (ω : Behaviour) : Set Behaviour :=
  {r | ∃ N, ∀ n, N ≤ n → J.verdict (boolPrefix ω n) r = true}

/-- “Pω is the probability that for respondent ω the judge finally settles on yes.” (Appendix A.6) -/
def ProbabilityOfYes (μ : MeasureTheory.Measure Behaviour)
    (J : RandomizedMethod) (ω : Behaviour) : ℝ :=
  (μ (SettledYesEvent J ω)).toReal

/-- “For a computable judge, the questions and verdicts are events automatically.” (Appendix A.6; finite-oracle computation of each output) -/
def ComputableRandomizedMethod (J : RandomizedMethod) : Prop :=
  ∃ qrun : List Bool × List Bool → Option ℕ,
    ∃ vrun : List Bool × List Bool → Option Bool,
      Computable qrun ∧ Computable vrun ∧
      (∀ s u v q, (∃ w, v = u ++ w) → qrun (s, u) = some q →
        qrun (s, v) = some q) ∧
      (∀ s u v b, (∃ w, v = u ++ w) → vrun (s, u) = some b →
        vrun (s, v) = some b) ∧
      (∀ s r, ∃ k, qrun (s, boolPrefix r k) = some (J.question s r)) ∧
      (∀ s r, ∃ k, vrun (s, boolPrefix r k) = some (J.verdict s r))

/-!
## The bridges

For every definition above a theorem says that it holds exactly when the notion of the repository
holds. No theorem of the paper is used as evidence for a bridge.
-/

namespace Bridge

open Describability
open Describability.CantorSpace (Cantor pref cyl coin half)
open Describability.RandomJudge (Settles MeasurableJudge UnifComputable EffJudge)

/-! ### Behaviours and methods (A.1, A.3) -/

/-- Behaviours are the points of Cantor space, the same type. -/
theorem spec_behaviour_eq : Behaviour = Cantor := rfl

#print axioms Bridge.spec_behaviour_eq

/-- Initial segments of any sequence: `(List.range n).map y` is `prefN y n`. -/
theorem map_range_eq {α : Type} (y : ℕ → α) (n : ℕ) : (List.range n).map y = prefN y n :=
  List.ext_getElem (by simp [prefN]) fun i h1 h2 => by simp [prefN]

#print axioms Bridge.map_range_eq

/-- Initial segments of a behaviour. -/
theorem spec_boolPrefix_eq (ω : Behaviour) (n : ℕ) : boolPrefix ω n = pref ω n :=
  map_range_eq ω n

#print axioms Bridge.spec_boolPrefix_eq

/-- `boolPrefix` is `prefN`, the form used for arbitrary answers. -/
theorem boolPrefix_eq_prefN (ω : Behaviour) (n : ℕ) : boolPrefix ω n = prefN ω n :=
  map_range_eq ω n

#print axioms Bridge.boolPrefix_eq_prefN

/-- "Says yes from some point on", in the words of the repository. -/
theorem spec_eventuallySaysYes_iff (M : Method) (ω : Behaviour) :
    EventuallySaysYes M ω ↔ ∃ s, ∀ t ≥ s, M (pref ω t) = true := by
  simp only [EventuallySaysYes, spec_boolPrefix_eq, ge_iff_le]

#print axioms Bridge.spec_eventuallySaysYes_iff

/-- "M verifies H in the limit". -/
theorem spec_verifiesInLimit_iff (M : Method) (H : Set Behaviour) :
    VerifiesInLimit M H ↔ ∀ ω : Cantor, ω ∈ H ↔ ∃ s, ∀ t ≥ s, M (pref ω t) = true := by
  simp only [VerifiesInLimit, spec_eventuallySaysYes_iff]

#print axioms Bridge.spec_verifiesInLimit_iff

/-- Verifiable in the limit by some method. -/
theorem spec_verifiableInLimit_iff (H : Set Behaviour) :
    (∃ M : Method, VerifiesInLimit M H) ↔ CantorSpace.LimitVerifiable H := by
  simp only [spec_verifiesInLimit_iff]; rfl

#print axioms Bridge.spec_verifiableInLimit_iff

/-- "M verifies H with certainty". -/
theorem spec_verifiesWithCertainty_iff (M : Method) (H : Set Behaviour) :
    VerifiesWithCertainty M H ↔ ∀ ω : Cantor, ω ∈ H ↔ ∃ n, M (pref ω n) = true := by
  simp only [VerifiesWithCertainty, spec_boolPrefix_eq]

#print axioms Bridge.spec_verifiesWithCertainty_iff

/-- Verifiable with certainty by some method. -/
theorem spec_verifiableWithCertainty_iff (H : Set Behaviour) :
    (∃ M : Method, VerifiesWithCertainty M H) ↔ CantorSpace.SurelyVerifiable H := by
  simp only [spec_verifiesWithCertainty_iff]; rfl

#print axioms Bridge.spec_verifiableWithCertainty_iff

/-- Effectively verifiable in the limit. -/
theorem spec_effectivelyVerifiableInLimit_iff (H : Set Behaviour) :
    EffectivelyVerifiableInLimit H ↔ CantorSpace.EffLimitVerifiable H := by
  simp only [EffectivelyVerifiableInLimit, spec_verifiesInLimit_iff]; rfl

#print axioms Bridge.spec_effectivelyVerifiableInLimit_iff

/-- Effectively refutable with certainty. -/
theorem spec_effectivelyRefutableWithCertainty_iff (H : Set Behaviour) :
    EffectivelyRefutableWithCertainty H ↔ CantorSpace.EffSurelyRefutable H := by
  simp only [EffectivelyRefutableWithCertainty, spec_verifiesWithCertainty_iff]; rfl

#print axioms Bridge.spec_effectivelyRefutableWithCertainty_iff

/-- The computable behaviours. -/
theorem spec_K_eq : _root_.K = CantorSpace.K := rfl

#print axioms Bridge.spec_K_eq

/-- KK_f is the hypothesis with the single element f; the repository writes it `{f}`. -/
theorem spec_KK_eq (f : ℕ → Bool) : KK f = {f} := by
  ext ω; exact ⟨fun h => funext h, fun h n => congrFun h n⟩

#print axioms Bridge.spec_KK_eq

/-- "Excludes every machine". -/
theorem spec_excludes_iff (H : Set Behaviour) :
    (∀ ω, ω ∈ H → ¬ Computable ω) ↔ CantorSpace.ExcludesMachines H := Iff.rfl

#print axioms Bridge.spec_excludes_iff

/-! ### The first output of a finite procedure

Both the Turing functionals and the computable judges of the specification keep an output once it
has appeared; the procedures of the repository need not. `firstSome` turns the second kind into
the first. -/

section First

variable {β γ δ : Type}

/-- The first output among `T (w↾0) 0, …, T (w↾(N - 1)) (N - 1)`. -/
def firstBelow (T : List δ → ℕ → Option γ) (w : List δ) : ℕ → Option γ
  | 0 => none
  | N + 1 => (firstBelow T w N).elim (T (w.take N) N) some

/-- The first output among `T (w↾0) 0, …, T (w↾|w|) |w|`. -/
def firstSome (T : List δ → ℕ → Option γ) (w : List δ) : Option γ := firstBelow T w (w.length + 1)

/-- No output below N. -/
theorem firstBelow_eq_none (T : List δ → ℕ → Option γ) (w : List δ) (N : ℕ) :
    firstBelow T w N = none ↔ ∀ m < N, T (w.take m) m = none := by
  induction N with
  | zero => simp [firstBelow]
  | succ N ih =>
    rw [firstBelow, Nat.forall_lt_succ_right, ← ih]
    cases firstBelow T w N <;> simp

#print axioms Bridge.firstBelow_eq_none

/-- The first output below N. -/
theorem firstBelow_eq_some (T : List δ → ℕ → Option γ) (w : List δ) (N : ℕ) (c : γ) :
    firstBelow T w N = some c ↔ ∃ n < N, T (w.take n) n = some c ∧
      ∀ m < n, T (w.take m) m = none := by
  induction N with
  | zero => simp [firstBelow]
  | succ N ih =>
    rw [firstBelow, Nat.exists_lt_succ_right, ← ih, ← firstBelow_eq_none]
    cases firstBelow T w N <;> simp

#print axioms Bridge.firstBelow_eq_some

/-- What `firstSome` returns. -/
theorem firstSome_eq_some (T : List δ → ℕ → Option γ) (w : List δ) (c : γ) :
    firstSome T w = some c ↔ ∃ n ≤ w.length, T (w.take n) n = some c ∧
      ∀ m < n, T (w.take m) m = none := by
  simp only [firstSome, firstBelow_eq_some, Nat.lt_succ_iff]

#print axioms Bridge.firstSome_eq_some

/-- `firstSome` keeps its output on longer inputs. -/
theorem firstSome_append (T : List δ → ℕ → Option γ) (u v : List δ) (c : γ)
    (h : firstSome T u = some c) : firstSome T (u ++ v) = some c := by
  rw [firstSome_eq_some] at h ⊢
  obtain ⟨n, hn, h1, h2⟩ := h
  have ht : ∀ m ≤ n, (u ++ v).take m = u.take m := fun m hm =>
    List.take_append_of_le_length (hm.trans hn)
  exact ⟨n, by simp; omega, by rw [ht n le_rfl]; exact h1,
    fun m hm => by rw [ht m hm.le]; exact h2 m hm⟩

#print axioms Bridge.firstSome_append

/-- `firstSome` is computable if the outputs are. -/
theorem computable_firstSome [Primcodable β] [Primcodable γ] [Primcodable δ]
    {T : β → List δ → ℕ → Option γ}
    (hT : Computable fun p : β × List δ × ℕ => T p.1 p.2.1 p.2.2) :
    Computable fun p : β × List δ => firstSome (T p.1) p.2 := by
  have h1 : Computable fun q : (β × List δ) × ℕ × Option γ =>
      T q.1.1 (q.1.2.take q.2.1) q.2.1 :=
    (hT.comp ((Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
      (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))).to_comp)).of_eq fun _ => rfl
  have h2 : Computable₂ fun (_ : (β × List δ) × ℕ × Option γ) (c : γ) => some c :=
    Computable.option_some.comp Computable.snd
  have hstep : Computable₂ fun (p : β × List δ) (r : ℕ × Option γ) =>
      r.2.elim (T p.1 (p.2.take r.1) r.1) some :=
    (Computable.option_casesOn (Computable.snd.comp Computable.snd) h1 h2).of_eq fun q => by
      simp only; cases q.2.2 <;> rfl
  refine (Computable.nat_rec (Computable.succ.comp (Computable.list_length.comp Computable.snd))
    (Computable.const none) hstep).of_eq fun p => ?_
  have : ∀ N, (Nat.rec none (fun n r => r.elim (T p.1 (p.2.take n) n) some) N : Option γ) =
      firstBelow (T p.1) p.2 N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => simp only at ih ⊢; rw [ih]; rfl
  exact this p.2.length.succ

#print axioms Bridge.computable_firstSome

end First

/-! ### Witness formats and hyperarithmetical functions (A.5, B.13) -/

/-- Initial segments of a behaviour with natural-number answers. -/
theorem spec_natPrefix_eq (y : NatBehaviour) (n : ℕ) : natPrefix y n = prefN y n :=
  map_range_eq y n

#print axioms Bridge.spec_natPrefix_eq

/-- "The functional outputs a at n on y": a coherent functional of the specification outputs
exactly what the repository calls `Outputs`. -/
theorem spec_outputs_iff (Φ : TuringFunctional) (y : NatBehaviour) (n a : ℕ) :
    (∃ k, Φ.run (natPrefix y k, n) = some a) ↔ Outputs (fun l n => Φ.run (l, n)) y n a := by
  classical
  simp only [spec_natPrefix_eq]
  constructor
  · intro h
    refine ⟨Nat.find h, Nat.find_spec h, fun L' hL' => ?_⟩
    cases hr : Φ.run (prefN y L', n) with
    | none => exact hr
    | some b =>
      have hle : L' ≤ Nat.find h := hL'.le
      have hc := Φ.coherent (prefN y L') (prefN y (Nat.find h)) n b
        ⟨(prefN y (Nat.find h)).drop L', by
          conv_lhs => rw [← List.take_append_drop L' (prefN y (Nat.find h)), take_prefN y hle]⟩ hr
      rw [Nat.find_spec h] at hc
      cases hc
      exact absurd hr (Nat.find_min h hL')
  · rintro ⟨L, hL, -⟩; exact ⟨L, hL⟩

#print axioms Bridge.spec_outputs_iff

/-- A witness format of the specification is a format of the repository with the same Φ and H. -/
theorem spec_isWitnessFormat_iff (f : ℕ → ℕ) (Φ : TuringFunctional) (H : Set NatBehaviour) :
    IsWitnessFormat f Φ H ↔ CertFormat f (fun l n => Φ.run (l, n)) H := by
  simp only [IsWitnessFormat, CertFormat, spec_outputs_iff]
  exact ⟨fun h => ⟨Φ.computable_run, h⟩, fun h => h.2⟩

#print axioms Bridge.spec_isWitnessFormat_iff

/-- Conversely, every functional of the repository can be replaced by a coherent one with the same
outputs, so the two notions of a format allow the same f and H. -/
theorem spec_exists_witnessFormat_iff (f : ℕ → ℕ) (H : Set NatBehaviour) :
    (∃ Φ, IsWitnessFormat f Φ H) ↔ ∃ Φ : List ℕ → ℕ → Option ℕ, CertFormat f Φ H := by
  refine ⟨fun ⟨Φ, h⟩ => ⟨_, (spec_isWitnessFormat_iff f Φ H).1 h⟩, ?_⟩
  rintro ⟨Φ, hΦ, hne, h⟩
  have hT : Computable fun p : ℕ × List ℕ × ℕ => Φ p.2.1 p.1 :=
    hΦ.comp (Computable.fst.comp Computable.snd) Computable.fst
  refine ⟨⟨fun p => firstSome (fun l _ => Φ l p.2) p.1,
    ((computable_firstSome (T := fun n l _ => Φ l n) hT).comp
      (Computable.pair Computable.snd Computable.fst)).of_eq fun _ => rfl, ?_⟩, hne, ?_⟩
  · rintro s _ n a ⟨u, rfl⟩ hs
    exact firstSome_append _ s u a hs
  · intro y hy n
    obtain ⟨L, hL, hlt⟩ := h y hy n
    refine ⟨L, (firstSome_eq_some (fun l _ => Φ l n) _ _).2 ⟨L, ?_, ?_, fun m hm => ?_⟩⟩
    · simp [spec_natPrefix_eq]
    · rw [spec_natPrefix_eq, take_prefN y le_rfl]; exact hL
    · rw [spec_natPrefix_eq, take_prefN y hm.le]; exact hlt m hm

#print axioms Bridge.spec_exists_witnessFormat_iff

/-- Effectively refutable with certainty, for natural-number answers. -/
theorem spec_effectivelyRefutableNat_iff (H : Set NatBehaviour) :
    EffectivelyRefutableNatWithCertainty H ↔ EffSurelyRefutableN H := by
  simp only [EffectivelyRefutableNatWithCertainty, spec_natPrefix_eq]; rfl

#print axioms Bridge.spec_effectivelyRefutableNat_iff

/-- Σ¹₁ sets. -/
theorem spec_sigma11_iff {α : Type} [Primcodable α] (A : Set α) :
    Sigma11Definable A ↔ Sigma11 A := by
  simp only [Sigma11Definable, spec_natPrefix_eq]
  exact ⟨fun ⟨T, hT, h⟩ => ⟨fun a l => T (a, l), hT, h⟩,
    fun ⟨B, hB, h⟩ => ⟨fun p => B p.1 p.2, hB, h⟩⟩

#print axioms Bridge.spec_sigma11_iff

/-- Δ¹₁ sets. -/
theorem spec_delta11_iff {α : Type} [Primcodable α] (A : Set α) :
    Delta11Definable A ↔ Delta11 A :=
  and_congr (spec_sigma11_iff A) (spec_sigma11_iff Aᶜ)

#print axioms Bridge.spec_delta11_iff

/-- Hyperarithmetical functions. -/
theorem spec_hyperarithmetical_iff (f : ℕ → ℕ) : Hyperarithmetical f ↔ Hyperarithmetic f :=
  spec_delta11_iff _

#print axioms Bridge.spec_hyperarithmetical_iff

/-- "f has a witness format in which H is effectively refutable with certainty". -/
theorem spec_hasFormat_iff (f : ℕ → ℕ) : HasEffectivelyRefutableWitnessFormat f ↔
    ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧ EffSurelyRefutableN H := by
  simp only [HasEffectivelyRefutableWitnessFormat, spec_effectivelyRefutableNat_iff]
  constructor
  · rintro ⟨Φ, H, h1, h2⟩; exact ⟨_, H, (spec_isWitnessFormat_iff f Φ H).1 h1, h2⟩
  · rintro ⟨Φ, H, h1, h2⟩
    obtain ⟨Φ', h'⟩ := (spec_exists_witnessFormat_iff f H).2 ⟨Φ, h1⟩
    exact ⟨Φ', H, h', h2⟩

#print axioms Bridge.spec_hasFormat_iff

/-! ### Games (A.7) -/

/-- The choice of the coding of a finite type does not matter: with any two `Primcodable`
instances on the finite type S the same functions into S are computable. So the technical
instance added to the specification does not influence which local models count as machines. -/
theorem computable_instance_independent {β S : Type} [Primcodable β] [Finite S]
    (i₁ i₂ : Primcodable S) (f : β → S) :
    @Computable β S _ i₁ f ↔ @Computable β S _ i₂ f := by
  have h12 : @Computable S S i₁ i₂ id  :=
    @Primrec.to_comp S S i₁ i₂ id (@Primrec.dom_finite S S i₁ i₂ _ id)
  have h21 : @Computable S S i₂ i₁ id  :=
    @Primrec.to_comp S S i₂ i₁ id (@Primrec.dom_finite S S i₂ i₁ _ id)
  exact ⟨fun h => @Computable.comp β S S _ i₁ i₂ id f h12 h,
    fun h => @Computable.comp β S S _ i₂ i₁ id f h21 h⟩

#print axioms Bridge.computable_instance_independent

/-- The special case for local models and answer tables. -/
theorem localModel_instance_independent {d : ℕ} {Q A Question : Type} [Finite Q] [Finite A]
    [Primcodable Question] (i₁ i₂ : Primcodable (AnswerTable d Q A))
    (M : LocalModel d Q A Question) :
    @Computable _ _ _ i₁ M ↔ @Computable _ _ _ i₂ M :=
  computable_instance_independent i₁ i₂ M

#print axioms Bridge.localModel_instance_independent

/-- A game of the specification as a game of the repository: the tables are the answer tables. -/
def toGame {d : ℕ} {Q A Question : Type} (G : Game d Q A Question) :
    Bell.Game (AnswerTable d Q A) Question := ⟨G⟩

/-- The questions so far. -/
theorem spec_questionHistory_eq {Question : Type} (z : ℕ → Question) (n : ℕ) :
    questionHistory z n = prefN z n := map_range_eq z n

#print axioms Bridge.spec_questionHistory_eq

/-- Unguessable question sequences. -/
theorem spec_unguessable_iff {Question : Type} [Primcodable Question] (z : ℕ → Question) :
    Unguessable z ↔ Bell.Unguessable z := by
  simp only [Unguessable, Bell.Unguessable, spec_questionHistory_eq, eq_comm]

#print axioms Bridge.spec_unguessable_iff

/-- "Wins every round". -/
theorem spec_winsEveryRound_iff {d : ℕ} {Q A Question : Type} (G : Game d Q A Question)
    (z : ℕ → Question) (M : LocalModel d Q A Question) :
    WinsEveryRound G z M ↔ Bell.WinsAll (toGame G) M z := by
  simp only [WinsEveryRound, Bell.WinsAll, spec_questionHistory_eq, toGame]

#print axioms Bridge.spec_winsEveryRound_iff

/-- "Every table loses on at least one question". -/
theorem spec_everyTableLoses_iff {d : ℕ} {Q A Question : Type} (G : Game d Q A Question) :
    (∀ t, ∃ q, G t q = false) ↔ (toGame G).NoPerfect := Iff.rfl

#print axioms Bridge.spec_everyTableLoses_iff

/-- "For every question there is a table that wins on all the others". -/
theorem spec_oneQuestionSacrificed_iff {d : ℕ} {Q A Question : Type} (G : Game d Q A Question) :
    (∀ q, ∃ t, ∀ q', q' ≠ q → G t q' = true) ↔ (toGame G).Critical := Iff.rfl

#print axioms Bridge.spec_oneQuestionSacrificed_iff

/-- The sum modulo 2. -/
theorem spec_boolXor_eq (a b : Bool) : boolXor a b = xor a b := by cases a <;> cases b <;> rfl

#print axioms Bridge.spec_boolXor_eq

/-- The three GHZ devices receive x, y and x ⊕ y. -/
theorem spec_ghzQuestionProfile_eq (q : Bool × Bool) :
    ghzQuestionProfile q = ![q.1, q.2, xor q.1 q.2] := by
  funext i; fin_cases i <;> simp [ghzQuestionProfile, spec_boolXor_eq]

#print axioms Bridge.spec_ghzQuestionProfile_eq

/-- The two CHSH devices receive x and y. -/
theorem spec_chshQuestionProfile_eq (q : Bool × Bool) : chshQuestionProfile q = ![q.1, q.2] := by
  funext i; fin_cases i <;> simp [chshQuestionProfile]

#print axioms Bridge.spec_chshQuestionProfile_eq

/-- The answer tables of two devices, in the form used by the repository. -/
def table₂ : AnswerTable 2 Bool Bool ≃ (Bool × Bool) × (Bool × Bool) where
  toFun t := ((t 0 false, t 0 true), (t 1 false, t 1 true))
  invFun s := ![fun b => bif b then s.1.2 else s.1.1, fun b => bif b then s.2.2 else s.2.1]
  left_inv t := by funext i b; fin_cases i <;> cases b <;> rfl
  right_inv s := rfl

/-- The answer tables of three devices, in the form used by the repository. -/
def table₃ : AnswerTable 3 Bool Bool ≃ (Bool × Bool) × (Bool × Bool) × (Bool × Bool) where
  toFun t := ((t 0 false, t 0 true), (t 1 false, t 1 true), (t 2 false, t 2 true))
  invFun s := ![fun b => bif b then s.1.2 else s.1.1, fun b => bif b then s.2.1.2 else s.2.1.1,
    fun b => bif b then s.2.2.2 else s.2.2.1]
  left_inv t := by funext i b; fin_cases i <;> cases b <;> rfl
  right_inv s := rfl

/-- The CHSH game. -/
theorem spec_chshGame_eq (t : AnswerTable 2 Bool Bool) (q : Bool × Bool) :
    chshGame t q = Bell.chsh.win (table₂ t) q := by
  obtain ⟨x, y⟩ := q
  simp only [chshGame, Bell.chsh, table₂, spec_boolXor_eq]
  cases x <;> cases y <;> simp [Bool.beq_eq_decide_eq]

#print axioms Bridge.spec_chshGame_eq

/-- The GHZ game. -/
theorem spec_ghzGame_eq (t : AnswerTable 3 Bool Bool) (q : Bool × Bool) :
    ghzGame t q = Bell.ghz.win (table₃ t) q := by
  obtain ⟨x, y⟩ := q
  simp only [ghzGame, Bell.ghz, table₃, spec_boolXor_eq]
  cases x <;> cases y <;> simp [Bool.beq_eq_decide_eq]

#print axioms Bridge.spec_ghzGame_eq

/-- Winning every round of a game does not depend on how the tables are written. -/
theorem wins_table_iff {d : ℕ} {Q A S Question : Type} {G : Game d Q A Question}
    {G' : Bell.Game S Question} (e : AnswerTable d Q A ≃ S) (hG : ∀ t q, G t q = G'.win (e t) q)
    (z : ℕ → Question) (M : LocalModel d Q A Question) :
    WinsEveryRound G z M ↔ Bell.WinsAll G' (fun l => e (M l)) z := by
  simp only [WinsEveryRound, Bell.WinsAll, spec_questionHistory_eq, hG]

#print axioms Bridge.wins_table_iff

/-- The existence of a winning computable model does not depend on it either. -/
theorem exists_machine_table_iff {d : ℕ} {Q A S Question : Type} [Finite Q] [Finite A]
    [Primcodable (AnswerTable d Q A)] [Primcodable S] [Primcodable Question]
    {G : Game d Q A Question} {G' : Bell.Game S Question} (e : AnswerTable d Q A ≃ S)
    (hG : ∀ t q, G t q = G'.win (e t) q) (z : ℕ → Question) :
    (∃ M : LocalModel d Q A Question, Computable M ∧ WinsEveryRound G z M) ↔
      ∃ B : List Question → S, Computable B ∧ Bell.WinsAll G' B z := by
  have : Finite S := Finite.of_equiv _ e
  constructor
  · rintro ⟨M, hM, hw⟩
    exact ⟨_, (Primrec.dom_finite e).to_comp.comp hM, (wins_table_iff e hG z M).1 hw⟩
  · rintro ⟨B, hB, hw⟩
    refine ⟨fun l => e.symm (B l), (Primrec.dom_finite e.symm).to_comp.comp hB,
      (wins_table_iff e hG z _).2 ?_⟩
    simpa using hw

#print axioms Bridge.exists_machine_table_iff

/-- The own questions of a device so far are a function of all the questions so far. -/
theorem spec_ghzDeviceHistory_eq (z : ℕ → Bool × Bool) (i : Fin 3) (n : ℕ) :
    ghzDeviceHistory z i n = (prefN z n).map fun q => ghzQuestionProfile q i := by
  rw [← spec_questionHistory_eq, questionHistory, List.map_map]; rfl

#print axioms Bridge.spec_ghzDeviceHistory_eq

/-- Three separate devices. A device of the specification sees its own earlier questions; a device
of the repository sees all earlier questions. Winning means the same if the second kind of device
ignores what the first kind does not see. So the devices of the specification are a special case of
those of the repository, and the two models are not the same. -/
theorem spec_ghzDevicesWin_iff (D : GHZDevices) (z : ℕ → Bool × Bool) :
    GHZDevicesWinEveryRound D z ↔ ∀ n,
      xor (xor (D 0 ((prefN z n).map fun q => ghzQuestionProfile q 0) (z n).1)
        (D 1 ((prefN z n).map fun q => ghzQuestionProfile q 1) (z n).2))
        (D 2 ((prefN z n).map fun q => ghzQuestionProfile q 2) (xor (z n).1 (z n).2)) =
          ((z n).1 || (z n).2) := by
  simp only [GHZDevicesWinEveryRound, spec_ghzDeviceHistory_eq, spec_boolXor_eq]

#print axioms Bridge.spec_ghzDevicesWin_iff

/-- A computable device of the specification is a computable device of the repository. -/
theorem computable_ghzDevice {D : GHZDevice} (hD : Computable D) (i : Fin 3) :
    Computable₂ fun (l : List (Bool × Bool)) (b : Bool) =>
      D (l.map fun q => ghzQuestionProfile q i) b := by
  have hmap : Computable fun l : List (Bool × Bool) => l.map fun q => ghzQuestionProfile q i :=
    (Primrec.list_map Primrec.id (g := fun _ q => ghzQuestionProfile q i)
      ((Primrec.dom_finite fun q : Bool × Bool => ghzQuestionProfile q i).comp
        Primrec.snd)).to_comp
  have hev : Computable fun p : (Bool → Bool) × Bool => p.1 p.2 :=
    (Primrec.dom_finite _).to_comp
  exact hev.comp (Computable.pair ((hD.comp hmap).comp Computable.fst) Computable.snd)

#print axioms Bridge.computable_ghzDevice

/-! ### Judges with coin tosses (A.6) -/

/-- The judge of the specification as a judge of the repository: the coin tosses come first. The
questions of the specification have no counterpart here, because Theorem 21(a) does not use them. -/
def toJudge (J : RandomizedMethod) : Cantor → List Bool → Bool := fun r l => J.verdict l r

/-- "Each verdict is an event". -/
theorem spec_verdictEvent_iff (v : List Bool → Behaviour → Bool) :
    (∀ s b, MeasurableSet {r : Behaviour | v s r = b}) ↔
      MeasurableJudge (Ω := Cantor) fun r l => v l r := by
  refine ⟨fun h l => h l true, fun h s b => ?_⟩
  cases b with
  | true => exact h s
  | false =>
    have : {r : Behaviour | v s r = false} = {r : Behaviour | v s r = true}ᶜ := by
      ext r; simp
    rw [this]; exact (h s).compl

#print axioms Bridge.spec_verdictEvent_iff

/-- "The judge finally settles on yes". -/
theorem spec_settledYesEvent_eq (J : RandomizedMethod) (ω : Behaviour) :
    SettledYesEvent J ω = Settles (toJudge J) ω := by
  ext r
  simp only [SettledYesEvent, Settles, toJudge, boolPrefix_eq_prefN, ge_iff_le]

#print axioms Bridge.spec_settledYesEvent_eq

/-- The probability of settling on yes. -/
theorem spec_probabilityOfYes_eq (μ : Measure Behaviour) (J : RandomizedMethod) (ω : Behaviour) :
    ProbabilityOfYes μ J ω = μ.real (Settles (toJudge J) ω) := by
  rw [ProbabilityOfYes, spec_settledYesEvent_eq]; rfl

#print axioms Bridge.spec_probabilityOfYes_eq

/-- The cylinders form a π-system. -/
theorem isPiSystem_cyl : IsPiSystem {A : Set Cantor | ∃ l : List Bool, A = cyl l} := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ ⟨ω, hs, ht⟩
  rcases le_total s.length t.length with h | h
  · refine ⟨t, Set.inter_eq_right.2 fun z hz => ?_⟩
    simp only [cyl, Set.mem_ofPred_eq] at hs ht hz ⊢
    rw [← CantorSpace.take_pref z h, hz, ← ht, CantorSpace.take_pref ω h, hs]
  · refine ⟨s, Set.inter_eq_left.2 fun z hz => ?_⟩
    simp only [cyl, Set.mem_ofPred_eq] at hs ht hz ⊢
    rw [← CantorSpace.take_pref z h, hz, ← hs, CantorSpace.take_pref ω h, ht]

#print axioms Bridge.isPiSystem_cyl

/-- The cylinders generate the measurable sets. -/
theorem generateFrom_cyl : (inferInstance : MeasurableSpace Cantor) =
    MeasurableSpace.generateFrom {A : Set Cantor | ∃ l : List Bool, A = cyl l} := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨T, -, rfl⟩
    have e : (fun ω : Cantor => ω i) ⁻¹' T =
        ⋃ l ∈ {l : List Bool | l.length = i + 1 ∧ l.getD i false ∈ T}, cyl l := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, cyl]
      constructor
      · intro h
        exact ⟨pref ω (i + 1), ⟨CantorSpace.length_pref _ _, by
          rwa [CantorSpace.getD_pref ω (Nat.lt_succ_self i)]⟩, by rw [CantorSpace.length_pref]⟩
      · rintro ⟨l, ⟨h1, h2⟩, h3⟩
        rw [h1] at h3
        rwa [← h3, CantorSpace.getD_pref ω (Nat.lt_succ_self i)] at h2
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun l _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨l, rfl⟩
  · rintro _ ⟨l, rfl⟩
    exact (CantorSpace.isOpen_pref l.length fun s => s = l).measurableSet

#print axioms Bridge.generateFrom_cyl

/-- The law of the fair coin: the specification fixes it by the probabilities of the cylinders, the
repository constructs it. There is exactly one such law. -/
theorem spec_isFairCoinMeasure_iff (μ : Measure Behaviour) : IsFairCoinMeasure μ ↔ μ = coin half := by
  have hset : ∀ s : List Bool, {r : Behaviour | boolPrefix r s.length = s} = cyl s := fun s => by
    ext r; simp only [spec_boolPrefix_eq]; rfl
  simp only [IsFairCoinMeasure, hset]
  constructor
  · rintro ⟨hp, h⟩
    refine ext_of_generate_finite _ generateFrom_cyl isPiSystem_cyl ?_ (by simp)
    rintro _ ⟨l, rfl⟩
    rw [h, CantorSpace.coin_half_cyl, ENNReal.inv_pow]
  · rintro rfl
    exact ⟨inferInstance, fun s => by rw [CantorSpace.coin_half_cyl, ENNReal.inv_pow]⟩

#print axioms Bridge.spec_isFairCoinMeasure_iff

/-- Computable from the coin tosses: a finite procedure that keeps its output (specification)
against a computable relation (repository). -/
theorem spec_unifComputable_iff {β γ : Type} [Primcodable β] [Primcodable γ]
    (g : β → Behaviour → γ) :
    (∃ run : β × List Bool → Option γ, Computable run ∧
      (∀ s u v c, (∃ w, v = u ++ w) → run (s, u) = some c → run (s, v) = some c) ∧
      ∀ s r, ∃ k, run (s, boolPrefix r k) = some (g s r)) ↔
    UnifComputable fun (r : Cantor) (b : β) => g b r := by
  classical
  constructor
  · rintro ⟨run, hrun, hcoh, htot⟩
    have hdec : Computable₂ fun (a b : Option γ) => decide (a = b) :=
      (Primrec.eq (α := Option γ)).decide.to_comp
    refine ⟨fun b c w => decide (run (b, w) = some c), ?_, fun r b c => ?_⟩
    · exact hdec.comp (hrun.comp (Computable.pair Computable.fst
        (Computable.snd.comp Computable.snd)))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd))
    · simp only [decide_eq_true_eq, ← spec_boolPrefix_eq]
      constructor
      · rintro rfl; exact htot b r
      · rintro ⟨L, hL⟩
        obtain ⟨k, hk⟩ := htot b r
        have hext : ∀ {m n : ℕ}, m ≤ n → ∃ w, boolPrefix r n = boolPrefix r m ++ w := by
          intro m n hmn
          refine ⟨(boolPrefix r n).drop m, ?_⟩
          conv_lhs => rw [← List.take_append_drop m (boolPrefix r n)]
          rw [spec_boolPrefix_eq, spec_boolPrefix_eq, CantorSpace.take_pref r hmn]
        have h1 := hcoh b _ _ _ (hext (le_max_left L k)) hL
        have h2 := hcoh b _ _ _ (hext (le_max_right L k)) hk
        rw [h1] at h2
        exact (Option.some.inj h2).symm
  · rintro ⟨D, hD, h⟩
    let T : β → List Bool → ℕ → Option γ := fun b u n =>
      (Encodable.decode (α := γ) n.unpair.2).bind fun c =>
        bif D b c (u.take n.unpair.1) then some c else none
    have hT : Computable fun p : β × List Bool × ℕ => T p.1 p.2.1 p.2.2 := by
      have hdec : Computable fun p : β × List Bool × ℕ =>
          (Encodable.decode (α := γ) p.2.2.unpair.2 : Option γ) :=
        Computable.decode.comp (Computable.snd.comp
          (Computable.unpair.comp (Computable.snd.comp Computable.snd)))
      have hDc : Computable fun q : (β × List Bool × ℕ) × γ =>
          D q.1.1 q.2 (q.1.2.1.take q.1.2.2.unpair.1) :=
        hD.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.pair
          Computable.snd ((Primrec.list_take.to_comp).comp
            (Computable.fst.comp (Computable.unpair.comp
              (Computable.snd.comp (Computable.snd.comp Computable.fst))))
            (Computable.fst.comp (Computable.snd.comp Computable.fst)))))
      exact Computable.option_bind hdec (Computable.cond hDc
        (Computable.option_some.comp Computable.snd) (Computable.const none))
    have hTval : ∀ b (r : Cantor) n c, T b (pref r n) n = some c → c = g b r := by
      intro b r n c hc
      simp only [T, Option.bind_eq_some_iff] at hc
      obtain ⟨c', -, hc'⟩ := hc
      cases hD' : D b c' ((pref r n).take n.unpair.1) with
      | false => rw [hD'] at hc'; cases hc'
      | true =>
        rw [hD'] at hc'
        have : c' = c := Option.some.inj hc'
        subst this
        rw [CantorSpace.take_pref r (Nat.unpair_left_le n)] at hD'
        exact ((h r b c').2 ⟨_, hD'⟩).symm
    refine ⟨fun p => firstSome (T p.1) p.2, computable_firstSome hT, ?_, fun b r => ?_⟩
    · rintro s u _ c ⟨w, rfl⟩ hu
      exact firstSome_append _ u w c hu
    · obtain ⟨L, hL⟩ := (h r b (g b r)).1 rfl
      have hex : ∃ n, T b (pref r n) n = some (g b r) := by
        refine ⟨Nat.pair L (Encodable.encode (g b r)), ?_⟩
        have hle : L ≤ Nat.pair L (Encodable.encode (g b r)) := Nat.left_le_pair _ _
        simp [T, CantorSpace.take_pref r hle, hL]
      refine ⟨Nat.find hex, (firstSome_eq_some _ _ _).2 ⟨Nat.find hex, ?_, ?_, fun m hm => ?_⟩⟩
      · simp [boolPrefix]
      · rw [spec_boolPrefix_eq, CantorSpace.take_pref r le_rfl]; exact Nat.find_spec hex
      · rw [spec_boolPrefix_eq, CantorSpace.take_pref r hm.le]
        cases hc : T b (pref r m) m with
        | none => rfl
        | some c => exact absurd (hTval b r m c hc ▸ hc) (Nat.find_min hex hm)

#print axioms Bridge.spec_unifComputable_iff

/-- A computable judge of the specification: its verdicts are an effective judge of the repository,
and its questions are computable from the coin tosses in the same sense. -/
theorem spec_computableRandomizedMethod_iff (J : RandomizedMethod) :
    ComputableRandomizedMethod J ↔
      EffJudge (toJudge J) ∧ UnifComputable fun (r : Cantor) (s : List Bool) => J.question s r := by
  have hv := spec_unifComputable_iff J.verdict
  have hq := spec_unifComputable_iff J.question
  constructor
  · rintro ⟨qrun, vrun, h1, h2, h3, h4, h5, h6⟩
    exact ⟨hv.1 ⟨vrun, h2, h4, h6⟩, hq.1 ⟨qrun, h1, h3, h5⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨vrun, a, b, c⟩ := hv.2 h1
    obtain ⟨qrun, d, e, f⟩ := hq.2 h2
    exact ⟨qrun, vrun, d, a, e, b, f, c⟩

#print axioms Bridge.spec_computableRandomizedMethod_iff

end Bridge
