import Describability.Oracle
import Describability.Coin

/-!
# Bell-type additional assumptions (the paper's third further direction)

In the paper: Section 5.3, third further direction: under which explicitly stated additional
assumption does being a non-machine become certifiable after all? The pattern is a Bell test:
separated devices, inputs chosen independently of them.

**Model.** In round n the judge draws a question z(n) ∈ Q. The question is split between the
devices; each device sees only its own part, plus everything that happened in the earlier rounds
(all earlier questions and answers) and any information shared in advance. What the devices do in
one round is therefore a *local table*: for each device, its answer to each possible own input. A
*local model* is a function A from the past to local tables. It is a *local machine model* if A is
computable. (Shared computable information is absorbed in A.) Randomness inside the devices is not
modelled; the locality of the devices and the assumption on the inputs are hypotheses of the
theorems, not axioms.

A *game* (`Game`) says which table wins on which question. Games used: CHSH (two devices) and the
GHZ game in Mermin's form (three devices). In both, every local table loses on some question. In
the GHZ game quantum devices win every round with certainty (Mermin 1990; Brassard, Broadbent &
Tapp 2005; a fact of quantum theory, not formalized here); in CHSH they do not (Tsirelson's
bound).

**The assumption on the inputs.** `Unguessable z`: every computable guessing rule, which names a
question for the next round from the questions so far, is right at least once. (A deterministic
form of "the inputs are chosen freely, independently of any machine".)

**Results.**
1. Certification: if z is unguessable and separated devices win every round on z, then the devices
   are not machines (`certifies_nonmachine`, `chsh_certifies`, `ghz_certifies`).
2. The assumption on the inputs is exactly right: a local machine model winning every round on z
   exists iff z is not unguessable (`chsh_iff`, `ghz_iff`). In particular, on computable inputs a
   local machine wins (`unguessable_not_computable`; the "computability loophole" of Bendersky et
   al. 2016).
3. Separation is needed: a machine that sees the whole question wins every round
   (`nonlocal_machine_wins`).
4. What is certified is a non-machine, not a non-local device: for every z some (non-computable)
   local model wins (`local_nonmachine_wins`).
5. The observable part, "the devices win every round", is effectively surely refutable
   (`wins_refutable`).
6. In `BellRandom.lean`: "unguessable" cannot be tested from outside, not even in the limit by an
   arbitrary judge; it holds with probability 1 for independent random inputs.

So certification moves the non-machine from the respondent to the judge: the judge must bring
inputs that are themselves not computable. The statistical version (a fixed excess over 3/4 of the
rounds, as in real CHSH experiments) is in `BellStat.lean` and `BellStatRandom.lean`.
-/

namespace Describability.Bell

open Set
open Describability.CantorSpace (computable_list_any)
open Describability.Interactive (LimitVerifiableN getElem?_prefN)

/-! ## Games and local models -/

/-- A one-round game: S is the set of local tables, Q the set of questions, `win s q` says whether
the devices win on question q with the local table s. -/
structure Game (S Q : Type) where
  /-- Does the local table s win on the question q? -/
  win : S → Q → Bool

/-- Every local table loses on some question (no perfect local deterministic strategy). -/
def Game.NoPerfect {S Q : Type} (G : Game S Q) : Prop := ∀ s, ∃ q, G.win s q = false

/-- For every question some local table wins on all the others. -/
def Game.Critical {S Q : Type} (G : Game S Q) : Prop := ∀ q, ∃ s, ∀ q', q' ≠ q → G.win s q' = true

/-- The local model A (past questions ↦ local table for this round) wins every round on the inputs
z. The earlier answers need not be listed as part of the past: they are determined by A and the
earlier questions (see `transcript_model`). -/
def WinsAll {S Q : Type} (G : Game S Q) (A : List Q → S) (z : ℕ → Q) : Prop :=
  ∀ n, G.win (A (prefN z n)) (z n) = true

/-- Every computable guessing rule (questions so far ↦ guess for the next one) is right at least
once on z. -/
def Unguessable {Q : Type} [Primcodable Q] (z : ℕ → Q) : Prop :=
  ∀ g : List Q → Q, Computable g → ∃ n, z n = g (prefN z n)

section General

variable {S Q : Type} [Primcodable S] [Primcodable Q] [Finite S] [Finite Q]

omit [Finite Q] in
/-- In the paper: Section 5.3, Bell-type assumption, certification. Assumptions: (separation) the
devices follow a local model A; (free inputs) the inputs z are unguessable. If the devices win
every round of a game without a perfect local table, then A is not computable: the devices are
not machines. The conclusion is deterministic, it holds for every single run, not only with
probability 1. -/
theorem certifies_nonmachine {G : Game S Q} (hG : G.NoPerfect) {z : ℕ → Q}
    (hz : Unguessable z) {A : List Q → S} (hA : WinsAll G A z) : ¬ Computable A := by
  intro hc
  choose bad hbad using hG
  have hb : Computable bad := (Primrec.dom_finite bad).to_comp
  obtain ⟨n, hn⟩ := hz (fun l => bad (A l)) (hb.comp hc)
  have := hA n
  rw [hn, hbad] at this
  exact Bool.noConfusion this

#print axioms Describability.Bell.certifies_nonmachine

/-- In the paper: Section 5.3, Bell-type assumption, exactness of the assumption on the inputs: for
a game in which every local table loses somewhere, but may lose on a single question of our
choice, a local machine model that wins every round on z exists exactly when z is not
unguessable. -/
theorem localMachine_iff {G : Game S Q} (hG : G.NoPerfect) (hc : G.Critical) (z : ℕ → Q) :
    (∃ A : List Q → S, Computable A ∧ WinsAll G A z) ↔ ¬ Unguessable z := by
  constructor
  · rintro ⟨A, hA, hw⟩ hz
    exact certifies_nonmachine hG hz hw hA
  · intro hz
    simp only [Unguessable] at hz
    push Not at hz
    obtain ⟨g, hg, hne⟩ := hz
    choose tab htab using hc
    exact ⟨fun l => tab (g l), (Primrec.dom_finite tab).to_comp.comp hg,
      fun n => htab _ _ (hne n)⟩

#print axioms Describability.Bell.localMachine_iff

omit [Primcodable S] [Primcodable Q] [Finite S] [Finite Q] in
/-- In the paper: Section 5.3, Bell-type assumption: what is certified is that the devices are not
machines, not that they communicate. In a game where the losing question can be chosen freely
(`Critical`, e.g. CHSH and GHZ) and with at least two questions, for every input sequence some local
model (in general not computable) wins every round. -/
theorem local_nonmachine_wins {G : Game S Q} (hc : G.Critical) (hQ : ∃ a b : Q, a ≠ b)
    (z : ℕ → Q) : ∃ A : List Q → S, WinsAll G A z := by
  choose tab htab using hc
  obtain ⟨a, b, hab⟩ := hQ
  have : ∀ q : Q, ∃ q', q ≠ q' := fun q => by
    by_cases h : q = a
    · exact ⟨b, h ▸ hab⟩
    · exact ⟨a, h⟩
  choose other hother using this
  refine ⟨fun l => tab (other (z l.length)), fun n => ?_⟩
  simp only [length_prefN]
  exact htab _ _ (hother _)

#print axioms Describability.Bell.local_nonmachine_wins

omit [Finite S] [Finite Q] in
/-- In the paper: Section 5.3, Bell-type assumption, the need for separation: if in every round some
table wins on the question of that round (every question is winnable), then a *machine* that sees
the whole question before the devices answer wins every round, on every input sequence. -/
theorem nonlocal_machine_wins [Finite Q] {G : Game S Q} (hw : ∀ q, ∃ s, G.win s q = true) :
    ∃ A : List Q → Q → S, Computable₂ A ∧
      ∀ (z : ℕ → Q) n, G.win (A (prefN z n) (z n)) (z n) = true := by
  choose tab htab using hw
  exact ⟨fun _ q => tab q, (Primrec.dom_finite tab).to_comp.comp Computable.snd,
    fun z n => htab (z n)⟩

#print axioms Describability.Bell.nonlocal_machine_wins

/-! ## Models that see the earlier answers -/

/-- A round with the answers: `out s q` are the answers given by the table s on the question q. The
transcript of a model that sees the earlier questions *and answers*. -/
def trans {R : Type} (out : S → Q → R) (A : List (Q × R) → S) (l : List Q) : List (Q × R) :=
  Nat.rec [] (fun n t => (l[n]?).elim t fun q => t ++ [(q, out (A t) q)]) l.length

omit [Primcodable S] [Primcodable Q] [Finite S] [Finite Q] in
-- Auxiliary lemma for the Bell-type model; no separate counterpart in the paper (formalization tool).
theorem trans_prefN {R : Type} (out : S → Q → R) (A : List (Q × R) → S) (z : ℕ → Q) (n : ℕ) :
    trans out A (prefN z (n + 1)) = trans out A (prefN z n) ++
      [(z n, out (A (trans out A (prefN z n))) (z n))] := by
  have key : ∀ L, ∀ m ≤ L, Nat.rec (motive := fun _ => List (Q × R)) []
      (fun n t => ((prefN z L)[n]?).elim t fun q => t ++ [(q, out (A t) q)]) m =
        Nat.rec (motive := fun _ => List (Q × R)) []
          (fun n t => t ++ [(z n, out (A t) (z n))]) m := by
    intro L m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hlt : m < L := by omega
      simp only at ih' ⊢
      rw [ih', getElem?_prefN]
      simp [hlt]
  have h : ∀ L, trans out A (prefN z L) = Nat.rec (motive := fun _ => List (Q × R)) []
      (fun n t => t ++ [(z n, out (A t) (z n))]) L := fun L => by
    have := key L L le_rfl
    rw [trans, length_prefN]
    exact this
  rw [h, h]

#print axioms Describability.Bell.trans_prefN

omit [Finite S] [Finite Q] in
/-- In the paper: Section 5.3, Bell-type model: devices that remember all earlier questions and
answers are covered by local models that depend on the earlier questions only, and computability is
preserved. -/
theorem transcript_model [Finite S] [Finite Q] {R : Type} [Primcodable R] (out : S → Q → R)
    {A : List (Q × R) → S} (hA : Computable A) :
    Computable fun l => A (trans out A l) := by
  have hout : Computable fun p : S × Q => out p.1 p.2 :=
    (Primrec.dom_finite fun p : S × Q => out p.1 p.2).to_comp
  have hget : Computable fun s : List Q × (ℕ × List (Q × R)) => s.1[s.2.1]? :=
    Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
  have ht : Computable fun s : List Q × (ℕ × List (Q × R)) => s.2.2 :=
    Computable.snd.comp Computable.snd
  have happ : Computable₂ fun (s : List Q × (ℕ × List (Q × R))) (q : Q) =>
      s.2.2 ++ [(q, out (A s.2.2) q)] := by
    have h1 : Computable fun p : (List Q × (ℕ × List (Q × R))) × Q =>
        (p.2, out (A p.1.2.2) p.2) :=
      Computable.pair Computable.snd (hout.comp (Computable.pair
        (hA.comp (ht.comp Computable.fst)) Computable.snd))
    exact (Primrec.list_concat.to_comp.comp (ht.comp Computable.fst) h1 :)
  have hstep : Computable₂ fun (l : List Q) (r : ℕ × List (Q × R)) =>
      (l[r.1]?).elim r.2 fun q => r.2 ++ [(q, out (A r.2) q)] := by
    refine (Computable.option_casesOn hget ht happ).of_eq fun s => ?_
    simp only
    cases s.1[s.2.1]? <;> rfl
  exact hA.comp (Computable.nat_rec Computable.list_length (Computable.const []) hstep)

#print axioms Describability.Bell.transcript_model

end General

/-! ## The inputs -/

/-- In the paper: Section 5.3, Bell-type assumption: unguessable inputs are not computable. If the
judge chooses the questions by a machine, the assumption fails. -/
theorem unguessable_not_computable {Q : Type} [Primcodable Q] [Finite Q]
    (hQ : ∃ a b : Q, a ≠ b) {z : ℕ → Q} (hz : Unguessable z) : ¬ Computable z := by
  intro hc
  obtain ⟨a, b, hab⟩ := hQ
  have : ∀ q : Q, ∃ q', q ≠ q' := fun q => by
    by_cases h : q = a
    · exact ⟨b, h ▸ hab⟩
    · exact ⟨a, h⟩
  choose other hother using this
  obtain ⟨n, hn⟩ := hz (fun l => other (z l.length))
    ((Primrec.dom_finite other).to_comp.comp (hc.comp Computable.list_length))
  rw [length_prefN] at hn
  exact hother _ hn

#print axioms Describability.Bell.unguessable_not_computable

/-- With only two possible questions "unguessable" would be the same as "not computable" (a wrong
guess determines the right one). With more questions it is a stronger condition. -/
theorem unguessable_bool_iff (z : ℕ → Bool) : Unguessable z ↔ ¬ Computable z := by
  refine ⟨unguessable_not_computable ⟨true, false, by decide⟩, fun hz g hg => ?_⟩
  by_contra h
  push Not at h
  -- z(n) is always the opposite of the guess, so z is computed by recursion
  have hcat : Computable₂ fun (_ : ℕ) (p : ℕ × List Bool) => p.2 ++ [!g p.2] :=
    Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.not.to_comp.comp (hg.comp (Computable.snd.comp Computable.snd)))
  have hpre : Computable fun n : ℕ => prefN z n := by
    refine (Computable.nat_rec (f := fun k : ℕ => k) (g := fun _ => ([] : List Bool))
      Computable.id (Computable.const []) hcat).of_eq fun k => ?_
    induction k with
    | zero => simp [prefN]
    | succ k ih =>
      simp only at ih ⊢
      rw [ih, prefN_succ]
      have := h k
      cases h1 : z k <;> cases h2 : g (prefN z k) <;> simp_all
  refine hz ((Primrec.not.to_comp.comp (hg.comp hpre)).of_eq fun n => ?_)
  have := h n
  cases h1 : z n <;> cases h2 : g (prefN z n) <;> simp_all

#print axioms Describability.Bell.unguessable_bool_iff

/-- In the paper: Section 5.3, Bell-type assumption, what the judge can observe: if a computable
criterion w decides each round (from the question and the answers), then "every round is won" is an
effectively surely refutable hypothesis about the transcript. So the certificate is of the same
kind as in Theorem 14: refutable. That it is never finally confirmed is
`wins_not_surelyVerifiable` (`BellStat.lean`). -/
theorem wins_refutable {T : Type} [Primcodable T] [Inhabited T] {w : T → Bool}
    (hw : Computable w) : EffSurelyRefutableN {y : ℕ → T | ∀ n, w (y n) = true} := by
  refine ⟨fun l => l.any fun t => !w t, ?_, fun y => ?_⟩
  · exact computable_list_any (f := fun l : List T => l) (p := fun _ t => !w t) Computable.id
      (Primrec.not.to_comp.comp (hw.comp Computable.snd))
  · simp only [mem_ofPred_eq, not_forall, Bool.not_eq_true, List.any_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, y n, by rw [prefN_succ]; simp, hn⟩
    · rintro ⟨n, t, ht, h⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ht
      exact ⟨i, h⟩

#print axioms Describability.Bell.wins_refutable

/-! ## CHSH and GHZ -/

/-- The CHSH game. Question: (x, y), one bit for each device. Table: ((a₀, a₁), (b₀, b₁)), the
answers to the inputs 0 and 1. Won if a ⊕ b = x ∧ y. -/
def chsh : Game ((Bool × Bool) × (Bool × Bool)) (Bool × Bool) where
  win s q := (xor (bif q.1 then s.1.2 else s.1.1) (bif q.2 then s.2.2 else s.2.1)) == (q.1 && q.2)

/-- The GHZ game in Mermin's form. The inputs of the three devices are x, y and x ⊕ y (their sum is
even). Table: the answers of the three devices to the inputs 0 and 1. Won if a ⊕ b ⊕ c is the
disjunction of the inputs. -/
def ghz : Game ((Bool × Bool) × (Bool × Bool) × (Bool × Bool)) (Bool × Bool) where
  win s q := (xor (xor (bif q.1 then s.1.2 else s.1.1) (bif q.2 then s.2.1.2 else s.2.1.1))
    (bif xor q.1 q.2 then s.2.2.2 else s.2.2.1)) == (q.1 || q.2)

/-- Every local table loses CHSH on some question (Bell's theorem in its combinatorial form). -/
theorem chsh_noPerfect : chsh.NoPerfect := by unfold Game.NoPerfect chsh; decide

#print axioms Describability.Bell.chsh_noPerfect

/-- In CHSH the losing question can be chosen freely. -/
theorem chsh_critical : chsh.Critical := by unfold Game.Critical chsh; decide

#print axioms Describability.Bell.chsh_critical

/-- Every local table loses the GHZ game on some question. -/
theorem ghz_noPerfect : ghz.NoPerfect := by unfold Game.NoPerfect ghz; decide

#print axioms Describability.Bell.ghz_noPerfect

/-- In the GHZ game the losing question can be chosen freely. -/
theorem ghz_critical : ghz.Critical := by unfold Game.Critical ghz; decide

#print axioms Describability.Bell.ghz_critical

/-- In the paper: Section 5.3, Bell-type assumption, CHSH: separated devices that win every round on
unguessable inputs are not machines. (Quantum devices do not win CHSH in every round.) -/
theorem chsh_certifies {z : ℕ → Bool × Bool} (hz : Unguessable z)
    {A : List (Bool × Bool) → (Bool × Bool) × (Bool × Bool)} (hA : WinsAll chsh A z) :
    ¬ Computable A :=
  certifies_nonmachine chsh_noPerfect hz hA

#print axioms Describability.Bell.chsh_certifies

/-- In the paper: Section 5.3, Bell-type assumption, GHZ, with the three devices written out
separately: A, B, C map (past questions, own input) to an answer. If they win every round on
unguessable inputs, then A, B and C are not all computable. -/
theorem ghz_certifies {z : ℕ → Bool × Bool} (hz : Unguessable z)
    {A B C : List (Bool × Bool) → Bool → Bool}
    (hw : ∀ n, xor (xor (A (prefN z n) (z n).1) (B (prefN z n) (z n).2))
      (C (prefN z n) (xor (z n).1 (z n).2)) = ((z n).1 || (z n).2)) :
    ¬ (Computable₂ A ∧ Computable₂ B ∧ Computable₂ C) := by
  rintro ⟨hA, hB, hC⟩
  have hp : ∀ {D : List (Bool × Bool) → Bool → Bool}, Computable₂ D →
      Computable fun l => (D l false, D l true) := fun hD =>
    Computable.pair (hD.comp Computable.id (Computable.const false))
      (hD.comp Computable.id (Computable.const true))
  refine certifies_nonmachine ghz_noPerfect hz
    (A := fun l => ((A l false, A l true), (B l false, B l true), (C l false, C l true)))
    (fun n => ?_) (Computable.pair (hp hA) (Computable.pair (hp hB) (hp hC)))
  have h := hw n
  have e : ∀ (D : List (Bool × Bool) → Bool → Bool) (l) (b : Bool),
      (bif b then D l true else D l false) = D l b := fun D l b => by cases b <;> rfl
  simp only [ghz, e, h, beq_self_eq_true]

#print axioms Describability.Bell.ghz_certifies

/-- In the paper: Section 5.3, Bell-type assumption, CHSH: a local machine model winning every round
on z exists exactly when z is not unguessable. -/
theorem chsh_iff (z : ℕ → Bool × Bool) :
    (∃ A, Computable A ∧ WinsAll chsh A z) ↔ ¬ Unguessable z :=
  localMachine_iff chsh_noPerfect chsh_critical z

#print axioms Describability.Bell.chsh_iff

/-- In the paper: Section 5.3, Bell-type assumption, GHZ: a local machine model winning every round
on z exists exactly when z is not unguessable. -/
theorem ghz_iff (z : ℕ → Bool × Bool) :
    (∃ A, Computable A ∧ WinsAll ghz A z) ↔ ¬ Unguessable z :=
  localMachine_iff ghz_noPerfect ghz_critical z

#print axioms Describability.Bell.ghz_iff

end Describability.Bell
