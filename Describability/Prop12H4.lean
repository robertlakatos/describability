import Describability.PA3

/-!
# Row H4 of Proposition 12 (the complete, consistent extensions of PA)

H4: the set {σₙ : ω(n) = 1} is a complete, consistent extension of PA.

**Formalization.** The query indices are formula codes (as in Proposition 13); for codes that
are not sentences the answer is 0. Th(ω) = {σ sentence : ω(⌜σ⌝) = 1}. ω ∈ H4 if

* (completeness) for every sentence σ, σ ∈ Th(ω) or ¬σ ∈ Th(ω);
* (consistency with PA) there is no finite F ⊆ Th(ω) with PA ⊢ ¬⋀F.

It follows that Th(ω) contains every theorem of PA and is deductively closed
(`H4_mem_of_prov`, `H4_closed`): so Th(ω) is indeed a complete, consistent extension of PA,
and every such extension arises in this way.

The steps of the paper's proof:
* H4 is nonempty: true arithmetic is an element (`trueArith_mem_H4`, from the soundness of PA);
* H4 is a Π⁰₁ class, hence effectively surely refutable (`H4_effSurelyRefutable`);
* H4 has no computable element (`H4_excludes`). The paper cites the theorems of Gödel and
  Rosser; here we prove a direct form of Rosser's argument: the program e obtained from the
  recursion theorem contradicts the answer given to its own Rosser sentence. This needs the
  Σ₁-completeness of PA (`PA3.lean`).
-/

namespace Describability

open Formula CantorSpace

/-! ## Σ₁ formula for primitive recursive search -/

/-- If g is primitive recursive, then "∃s g(e, s) = 1" can be written in Σ₁ form: ∃W D(W, e),
with D Δ₀. -/
theorem exists_sigma1D (g : ℕ → ℕ → ℕ) (hg : Primrec₂ g) :
    ∃ D : Formula, IsD0 D ∧ D.ClosedBelow 2 ∧ ∀ e : ℕ,
      ((∃ s, g e s = 1) ↔ ∃ W, Sat (scons W (scons e ρ₀)) D) := by
  obtain ⟨δ, hd, hc, hm, hs⟩ := reprS_of_primrec' (Nat.Primrec'.prim_iff₂.2 hg)
  let r : ℕ → ℕ := fun j => if j = 0 then 2 else if j = 1 then 0 else if j = 2 then 3 else 1
  let D : Formula := .ex (.and (.lt (.var 0) (.var 1)) (.ex (.and (.lt (.var 0)
    (.succ (.succ .zero))) (.and (.eq (.var 0) (.succ .zero)) (δ.rename r)))))
  refine ⟨D, .bex (by simp [Term.Fresh0]) (.bex (by simp [Term.Fresh0])
    (.and (.eq _ _) (hd.rename _))), ?_, fun e => ?_⟩
  · simp only [cb_ex, cb_and, cb_eq, cb_lt, cbT_var, cbT_zero, cbT_succ, D]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, trivial⟩, ⟨by omega, trivial⟩,
      closedBelow_rename hc fun j hj => ?_⟩
    simp only [r]; split_ifs <;> omega
  · have E : ∀ z s W, scons z (scons s (scons W (scons e ρ₀))) ∘ r =
        scons W (scons z (fun k => if k = 0 then e else s)) := by
      intro z s W
      funext j
      rcases j with _ | _ | _ | j <;> simp [r, scons]
    have hv : ∀ z s, envV (scons z (fun k => if k = 0 then e else s)) 2 =
        e ::ᵥ s ::ᵥ List.Vector.nil := fun z s => by
      apply List.Vector.ext
      intro k
      fin_cases k
      · simp [envV, scons]
      · simp [envV, scons]; rfl
    have hs' : ∀ s, (g e s = 1 ↔
        ∃ w, Sat (scons w (scons 1 (fun k => if k = 0 then e else s))) δ) := fun s => by
      have := hs (scons 1 (fun k => if k = 0 then e else s))
      simp only [hv, scons, List.Vector.head_cons, List.Vector.tail_cons] at this
      rw [← this]; exact eq_comm
    simp only [D, sat_ex, sat_and, sat_lt, sat_eq, sat_rename, E, Term.eval, scons]
    constructor
    · rintro ⟨s, hs1⟩
      obtain ⟨w, hw⟩ := (hs' s).1 hs1
      exact ⟨w + s + 1, s, by omega, 1, by omega, rfl, hm _ _ _ (by omega) hw⟩
    · rintro ⟨W, s, -, z, -, rfl, h⟩
      exact ⟨s, (hs' s).2 ⟨W, h⟩⟩

#print axioms Describability.exists_sigma1D

/-! ## "The program outputs v on input 0" in Σ₁ form -/

/-- The program with code e outputs v on input 0 within s steps. -/
def outStep (v e s : ℕ) : ℕ :=
  bif decide (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) 0 = some v) then 1 else 0

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_outStep (v : ℕ) : Primrec₂ (outStep v) :=
  Primrec.cond (Primrec.eq.decide.comp (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair Primrec.snd ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)) (Primrec.const 0)))
    (Primrec.const (some v))) (Primrec.const 1) (Primrec.const 0)

#print axioms Describability.primrec_outStep

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem outputs_iff (v : ℕ) (c : Nat.Partrec.Code) :
    v ∈ c.eval 0 ↔ ∃ s, outStep v (Encodable.encode c) s = 1 := by
  simp only [outStep, Denumerable.ofNat_encode, Nat.Partrec.Code.evaln_complete]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp [Option.mem_def.1 hk]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    by_contra h
    simp at hk
    exact h hk

#print axioms Describability.outputs_iff

noncomputable def outD (v : ℕ) : Formula := Classical.choose (exists_sigma1D _ (primrec_outStep v))

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem outD_spec (v : ℕ) : IsD0 (outD v) ∧ (outD v).ClosedBelow 2 ∧ ∀ e : ℕ,
    ((∃ s, outStep v e s = 1) ↔ ∃ W, Sat (scons W (scons e ρ₀)) (outD v)) :=
  Classical.choose_spec (exists_sigma1D _ (primrec_outStep v))

#print axioms Describability.outD_spec

/-- D_v^c(W): the program with code c outputs v (W is the witness bound), with c substituted. -/
noncomputable def outDc (v c : ℕ) : Formula := (outD v).inst 1 c

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem outDc_d0 (v c : ℕ) : IsD0 (outDc v c) := (outD_spec v).1.inst 1 c

#print axioms Describability.outDc_d0

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem outDc_closed (v c : ℕ) : (outDc v c).ClosedBelow 1 :=
  Formula.closedBelow_inst c (outD_spec v).2.1

#print axioms Describability.outDc_closed

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem sat_outDc (v c W : ℕ) (ρ : ℕ → ℕ) :
    Sat (scons W ρ) (outDc v c) ↔ Sat (scons W (scons c ρ)) (outD v) := by
  rw [outDc, Formula.sat_inst, insertAt_succ_scons, insertAt_zero]

#print axioms Describability.sat_outDc

/-! ## Congruence: the truth of a closed formula depends only on the free variables -/

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Term.eval_congr {k : ℕ} {t : Term} (h : t.ClosedBelow k) {ρ ρ' : ℕ → ℕ}
    (hρ : ∀ i < k, ρ i = ρ' i) : t.eval ρ = t.eval ρ' := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Term.eval, ih h]
  | add a b iha ihb => simp [Term.eval, iha h.1, ihb h.2]
  | mul a b iha ihb => simp [Term.eval, iha h.1, ihb h.2]
  | var i => exact hρ i h

#print axioms Describability.Term.eval_congr

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem Formula.sat_congr {φ : Formula} {k : ℕ} (h : φ.ClosedBelow k) {ρ ρ' : ℕ → ℕ}
    (hρ : ∀ i < k, ρ i = ρ' i) : Sat ρ φ ↔ Sat ρ' φ := by
  induction φ generalizing k ρ ρ' with
  | eq a b => simp [Sat, Term.eval_congr h.1 hρ, Term.eval_congr h.2 hρ]
  | lt a b => simp [Sat, Term.eval_congr h.1 hρ, Term.eval_congr h.2 hρ]
  | neg φ ih => simp [Sat, ih h hρ]
  | and φ ψ ihφ ihψ => simp [Sat, ihφ h.1 hρ, ihψ h.2 hρ]
  | ex φ ih =>
    simp only [Sat]
    refine exists_congr fun a => ih (k := k + 1) h fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact hρ i (by omega)

#print axioms Describability.Formula.sat_congr

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem outputs_iff' (v : ℕ) (c : Nat.Partrec.Code) (ρ : ℕ → ℕ) :
    v ∈ c.eval 0 ↔ ∃ W, Sat (scons W ρ) (outDc v (Encodable.encode c)) := by
  rw [outputs_iff, (outD_spec v).2.2]
  refine exists_congr fun W => ?_
  rw [sat_outDc]
  exact Formula.sat_congr (outD_spec v).2.1 fun i hi => by
    rcases i with _ | _ | i
    · rfl
    · rfl
    · omega

#print axioms Describability.outputs_iff'

/-! ## The Rosser sentence -/

/-- ρ_c = ∃W (D₀^c(W) ∧ ¬∃W' < W + 1 D₁^c(W')): "c outputs 0 earlier than 1". -/
noncomputable def rosser (c : ℕ) : Formula :=
  ex (and (outDc 0 c) (neg (ex (and (lt (.var 0) (.succ (.var 1))) (outDc 1 c)))))

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem rosser_body_d0 (c : ℕ) :
    IsD0 (and (outDc 0 c) (neg (ex (and (lt (.var 0) (.succ (.var 1))) (outDc 1 c))))) :=
  .and (outDc_d0 0 c) (.neg (.bex (by simp [Term.Fresh0]) (outDc_d0 1 c)))

#print axioms Describability.rosser_body_d0

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem rosser_body_closed (c : ℕ) :
    (and (outDc 0 c) (neg (ex (and (lt (.var 0) (.succ (.var 1))) (outDc 1 c))))).ClosedBelow 1 :=
  ⟨outDc_closed 0 c, ⟨⟨by simp [Term.ClosedBelow], by simp [Term.ClosedBelow]⟩,
    closedBelow_mono (outDc_closed 1 c) (by omega)⟩⟩

#print axioms Describability.rosser_body_closed

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem rosser_closed (c : ℕ) : (rosser c).ClosedBelow 0 := rosser_body_closed c

#print axioms Describability.rosser_closed

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_rosser_enc : Primrec fun c => enc (rosser c) := by
  have hi : ∀ v, Primrec fun c : ℕ => outDc v c := fun v =>
    primrec_inst.comp Primrec.id (Primrec.const (outD v, 1))
  exact primrec_enc.comp (primrec_ex.comp (primrec_and.comp (hi 0) (primrec_neg.comp
    (primrec_ex.comp (primrec_and.comp (Primrec.const _) (hi 1))))))

#print axioms Describability.primrec_rosser_enc

local macro "subs" : term =>
  `(by intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hx ⊢; tauto)

/-- If c outputs 0 on input 0, then PA ⊢ ρ_c. -/
theorem rosser_prov (c : Nat.Partrec.Code) (h0 : 0 ∈ c.eval 0) :
    Prov [rosser (Encodable.encode c)] := by
  obtain ⟨W0, hW0⟩ := (outputs_iff' 0 c ρ₀).1 h0
  refine sigma1_complete (rosser_body_d0 _) (rosser_body_closed _) (W := W0) ?_
  simp only [sat_and, sat_neg, sat_ex, sat_lt, Term.eval, scons, not_exists, not_and]
  refine ⟨hW0, fun W' _ hW' => ?_⟩
  have h1 : 1 ∈ c.eval 0 := (outputs_iff' 1 c (scons W0 ρ₀)).2 ⟨W', hW'⟩
  exact absurd (Part.mem_unique h0 h1) (by omega)

#print axioms Describability.rosser_prov

/-- The syntactic core of the Rosser refutation: if PA ⊢ ¬D₀(k̄) for every k and PA ⊢ D₁(W̄₁),
then PA ⊢ ¬∃W (D₀(W) ∧ ¬∃W' < W + 1 D₁(W')). (Case split on W < W₁, W = W₁, W₁ < W.) -/
theorem rosser_refut_aux {D0 D1 : Formula} (hc : D0.ClosedBelow 1) (W1 : ℕ)
    (hD0p : ∀ k, Prov [neg (subst0 (Term.numeral k) D0)])
    (hD1p : Prov [subst0 (Term.numeral W1) D1]) :
    Prov [neg (ex (and D0 (neg (ex (and (lt (.var 0) (.succ (.var 1))) D1)))))] := by
  have hB : ∀ Δ, ex (and (lt (.var 0) (.succ (.var 1))) D1) ∈ Δ →
      Prov (lt (Term.numeral W1) (.succ (.var 0)) :: Δ) → Prov Δ := by
    intro Δ hm hlt
    have : Prov (ex (and (lt (.var 0) (.succ (.var 1))) D1) :: Δ) := by
      refine prov_ex (Term.numeral W1) ?_
      simp only [subst0_and, subst0_lt, sb00_var0, sb_succ, sb00_var_succ]
      exact prov_and hlt (prov_mono hD1p (by intro x hx; simp at hx; simp [hx]))
    exact prov_mono this (by
      intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx <;> assumption)
  refine prov_all (prov_nand (prov_swap (prov_nn ?_)))
  refine prov_or_elim (ax_L3 (.var 0) (Term.numeral W1) _) ?_ ?_
  · exact prov_mono (prov_ball hc W1 [] fun k _ => hD0p k) subs
  · refine prov_or_elim (prov_em' (Formula.or (eq (.var 0) (Term.numeral W1))
      (lt (Term.numeral W1) (.var 0))) _) ?_ ?_
    · refine hB _ (by simp) (prov_imp_elim (ax_L2b _ _ _) (prov_or_intro ?_))
      exact prov_mono (prov_eq_symm (prov_em' (eq (.var 0) (Term.numeral W1))
        [neg (Formula.or (eq (.var 0) (Term.numeral W1)) (lt (Term.numeral W1) (.var 0))),
          ex (and (lt (.var 0) (.succ (.var 1))) D1), neg D0])) subs
    · refine hB _ (by simp) (prov_imp_elim (ax_L2b _ _ _) (prov_or_intro ?_))
      exact prov_mono (prov_em' (lt (Term.numeral W1) (.var 0))
        [neg (Formula.or (eq (.var 0) (Term.numeral W1)) (lt (Term.numeral W1) (.var 0))),
          ex (and (lt (.var 0) (.succ (.var 1))) D1), neg D0]) subs

#print axioms Describability.rosser_refut_aux

/-- If c outputs 1 on input 0, then PA ⊢ ¬ρ_c. -/
theorem rosser_refut (c : Nat.Partrec.Code) (h1 : 1 ∈ c.eval 0) :
    Prov [neg (rosser (Encodable.encode c))] := by
  obtain ⟨W1, hW1⟩ := (outputs_iff' 1 c ρ₀).1 h1
  have hD0 : ∀ k, ¬ Sat (scons k ρ₀) (outDc 0 (Encodable.encode c)) := fun k hk =>
    absurd (Part.mem_unique h1 ((outputs_iff' 0 c ρ₀).2 ⟨k, hk⟩)) (by omega)
  refine rosser_refut_aux (outDc_closed 0 _) W1 (fun k => ?_) ?_
  · have := (delta0_complete _ _ rfl ((outDc_d0 0 _).inst 0 k)
      (Formula.closedBelow_inst k (outDc_closed 0 _))).2 (by rw [sat_inst0]; exact hD0 k)
    rwa [inst0_eq_subst0] at this
  · have := (delta0_complete _ _ rfl ((outDc_d0 1 _).inst 0 W1)
      (Formula.closedBelow_inst W1 (outDc_closed 1 _))).1 (by rw [sat_inst0]; exact hW1)
    rwa [inst0_eq_subst0] at this

#print axioms Describability.rosser_refut

/-! ## H4 -/

/-- The sentences of Th(ω): ω(⌜σ⌝) = 1. -/
def Asserted (ω : Cantor) (σ : Formula) : Prop := σ.ClosedBelow 0 ∧ ω (enc σ) = true

/-- H4: the set {σₙ : ω(n) = 1} is a complete, consistent extension of PA. -/
def H4 : Set Cantor := {ω |
  (∀ n, ¬ (Formula.dec n).ClosedBelow 0 → ω n = false) ∧
  (∀ σ : Formula, σ.ClosedBelow 0 → ω (enc σ) = true ∨ ω (enc (neg σ)) = true) ∧
  (∀ F : List Formula, (∀ σ ∈ F, Asserted ω σ) → ¬ Prov (F.map neg))}

/-- Th(ω) contains every theorem of PA. -/
theorem H4_mem_of_prov {ω : Cantor} (hω : ω ∈ H4) {σ : Formula} (hc : σ.ClosedBelow 0)
    (h : Prov [σ]) : ω (enc σ) = true := by
  rcases hω.2.1 σ hc with h1 | h1
  · exact h1
  · exact absurd (by simpa using prov_nn h) (hω.2.2 [neg σ] (by simpa [Asserted] using ⟨hc, h1⟩))

#print axioms Describability.H4_mem_of_prov

/-- Th(ω) is deductively closed: if PA + F ⊢ σ, where F ⊆ Th(ω), then σ ∈ Th(ω). -/
theorem H4_closed {ω : Cantor} (hω : ω ∈ H4) {σ : Formula} (hc : σ.ClosedBelow 0)
    {F : List Formula} (hF : ∀ τ ∈ F, Asserted ω τ) (h : Prov (σ :: F.map neg)) :
    ω (enc σ) = true := by
  rcases hω.2.1 σ hc with h1 | h1
  · exact h1
  · refine absurd (prov_nn h) (hω.2.2 (neg σ :: F) ?_)
    intro τ hτ
    rcases List.mem_cons.1 hτ with rfl | hτ
    · exact ⟨hc, h1⟩
    · exact hF τ hτ

#print axioms Describability.H4_closed

/-- Of a sentence and its negation, it asserts exactly one. -/
theorem H4_exactly_one {ω : Cantor} (hω : ω ∈ H4) {σ : Formula} (hc : σ.ClosedBelow 0) :
    (ω (enc σ) = true ↔ ω (enc (neg σ)) = false) := by
  constructor
  · intro h1
    by_contra h2
    simp only [Bool.not_eq_false] at h2
    exact hω.2.2 [σ, neg σ] (by simp [Asserted, hc, h1, h2]; exact hc)
      (prov_ax (φ := neg σ) (by simp))
  · intro h2
    rcases hω.2.1 σ hc with h1 | h1
    · exact h1
    · rw [h1] at h2; exact absurd h2 (by simp)

#print axioms Describability.H4_exactly_one

/-! ### H4 is nonempty -/

open Classical in
/-- The characteristic sequence of true arithmetic (on formula codes). -/
noncomputable def trueArith : Cantor := fun n =>
  decide ((Formula.dec n).ClosedBelow 0 ∧ Sat ρ₀ (Formula.dec n))

/-- In the paper: "H4 is nonempty, because true arithmetic is a complete, consistent extension of
PA" (from the soundness of PA, `prov_sound`). -/
theorem trueArith_mem_H4 : trueArith ∈ H4 := by
  refine ⟨fun n hn => by simp [trueArith, hn], fun σ hc => ?_, fun F hF hp => ?_⟩
  · by_cases hs : Sat ρ₀ σ
    · left; simp [trueArith, dec_enc, hc, hs]
    · right; simp [trueArith, dec_enc, hs, Formula.cb_neg.2 hc]
  · obtain ⟨ψ, hψ, hs⟩ := prov_sound hp ρ₀
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hψ
    obtain ⟨hc, ht⟩ := hF τ hτ
    simp [trueArith, dec_enc, hc] at ht
    exact hs ht

#print axioms Describability.trueArith_mem_H4

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem H4_nonempty : H4.Nonempty := ⟨trueArith, trueArith_mem_H4⟩

#print axioms Describability.H4_nonempty

/-! ### H4 excludes all machines (Rosser) -/

/-- In the paper: Proposition 12, row H4, first column: H4 has no computable element. The paper
cites the theorems of Gödel (1931) and Rosser (1936). Here, Rosser's argument: by the
recursion theorem there is a program e that outputs 1 on input 0 if ω asserts its own Rosser
sentence ρ_e, and 0 otherwise. If it outputs 1, PA ⊢ ¬ρ_e, so ω also asserts ¬ρ_e: contradiction. If it
outputs 0, PA ⊢ ρ_e, so ω asserts ρ_e: contradiction. -/
theorem H4_excludes : ExcludesMachines H4 := by
  intro ω hω hcomp
  have hf : Partrec₂ fun (c : Nat.Partrec.Code) (_ : ℕ) =>
      (Part.some (bif ω (enc (rosser (Encodable.encode c))) then 1 else 0) : Part ℕ) := by
    have : Computable fun c : Nat.Partrec.Code => bif ω (enc (rosser (Encodable.encode c))) then 1 else 0 :=
      Computable.cond (hcomp.comp (primrec_rosser_enc.to_comp.comp Computable.encode))
        (Computable.const 1) (Computable.const 0)
    exact (this.comp Computable.fst).partrec.to₂
  obtain ⟨e, he⟩ := Nat.Partrec.Code.fixed_point₂ hf
  have hev : e.eval 0 = Part.some (bif ω (enc (rosser (Encodable.encode e))) then 1 else 0) := by
    rw [he]
  cases hb : ω (enc (rosser (Encodable.encode e))) with
  | true =>
    have h1 : 1 ∈ e.eval 0 := by rw [hev, hb]; exact Part.mem_some 1
    have hneg := H4_mem_of_prov hω (σ := neg (rosser _)) (rosser_closed _) (rosser_refut e h1)
    have := (H4_exactly_one hω (rosser_closed _)).1 hb
    rw [this] at hneg
    exact absurd hneg (by simp)
  | false =>
    have h0 : 0 ∈ e.eval 0 := by rw [hev, hb]; exact Part.mem_some 0
    have := H4_mem_of_prov hω (rosser_closed _) (rosser_prov e h0)
    rw [hb] at this
    exact absurd this (by simp)

#print axioms Describability.H4_excludes

/-! ### H4 is a Π⁰₁ class -/

/-- Violations visible on the initial segment: (i) 1 on a code that is not a sentence; (ii) both
σ and ¬σ are 0 (both codes inside the segment); (iii) some line of a valid derivation with code
c < |l| consists of negations of asserted sentences. -/
def checkH4 (l : List Bool) : Bool :=
  ((List.range l.length).any fun n => !Formula.cb 0 (Formula.dec n) && l.getD n false) ||
  ((List.range l.length).any fun n => Formula.cb 0 (Formula.dec n) &&
    decide (enc (neg (Formula.dec n)) < l.length) && !l.getD n false &&
    !l.getD (enc (neg (Formula.dec n))) false) ||
  ((List.range l.length).any fun c => ((Encodable.decode (α := List Line) c).map fun p =>
    valid p && (p.map Line.conc).any fun Γ => Γ.all fun ψ =>
      decide (tag ψ = 2) && Formula.cb 0 (c1 ψ) && decide (enc (c1 ψ) < l.length) &&
        l.getD (enc (c1 ψ)) false).getD false)

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem primrec_checkH4 : Primrec checkH4 := by
  have hand : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_bool₂ _
  have hor : Primrec₂ (fun a b : Bool => a || b) := Primrec.dom_bool₂ _
  have hcb : Primrec fun n : ℕ => Formula.cb 0 (Formula.dec n) :=
    (primrec_cb.comp (Primrec.const ()) (Primrec.pair primrec_dec (Primrec.const 0)))
  have hcbF : Primrec fun ψ : Formula => Formula.cb 0 ψ :=
    (primrec_cb.comp (Primrec.const ()) (Primrec.pair Primrec.id (Primrec.const 0)))
  have hget : Primrec₂ fun (l : List Bool) (n : ℕ) => l.getD n false :=
    (Primrec.list_getD false).comp Primrec.fst Primrec.snd
  have hrange : Primrec fun l : List Bool => List.range l.length :=
    Primrec.list_range.comp Primrec.list_length
  have h1 : Primrec fun l : List Bool => (List.range l.length).any fun n =>
      !Formula.cb 0 (Formula.dec n) && l.getD n false :=
    Primrec.list_any hrange (hand.comp (Primrec.not.comp (hcb.comp Primrec.snd)) hget).to₂
  have hnegc : Primrec fun n : ℕ => enc (neg (Formula.dec n)) :=
    primrec_enc.comp (primrec_neg.comp primrec_dec)
  have h2 : Primrec fun l : List Bool => (List.range l.length).any fun n =>
      Formula.cb 0 (Formula.dec n) && decide (enc (neg (Formula.dec n)) < l.length) &&
        !l.getD n false && !l.getD (enc (neg (Formula.dec n))) false :=
    Primrec.list_any hrange (hand.comp (hand.comp (hand.comp (hcb.comp Primrec.snd)
      (Primrec.nat_lt.decide.comp (hnegc.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)))
      (Primrec.not.comp hget)) (Primrec.not.comp (hget.comp Primrec.fst (hnegc.comp Primrec.snd)))).to₂
  -- (iii)
  have hpsi : Primrec₂ fun (l : List Bool) (ψ : Formula) =>
      decide (tag ψ = 2) && Formula.cb 0 (c1 ψ) && decide (enc (c1 ψ) < l.length) &&
        l.getD (enc (c1 ψ)) false :=
    hand.comp (hand.comp (hand.comp (Primrec.eq.decide.comp (primrec_tag.comp Primrec.snd)
      (Primrec.const 2)) (hcbF.comp (primrec_c1.comp Primrec.snd)))
      (Primrec.nat_lt.decide.comp (primrec_enc.comp (primrec_c1.comp Primrec.snd))
        (Primrec.list_length.comp Primrec.fst)))
      (hget.comp Primrec.fst (primrec_enc.comp (primrec_c1.comp Primrec.snd)))
  have hall : Primrec₂ fun (l : List Bool) (Γ : List Formula) => Γ.all fun ψ =>
      decide (tag ψ = 2) && Formula.cb 0 (c1 ψ) && decide (enc (c1 ψ) < l.length) &&
        l.getD (enc (c1 ψ)) false :=
    Primrec.list_all Primrec.snd (hpsi.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hany : Primrec₂ fun (l : List Bool) (p : List Line) => (p.map Line.conc).any fun Γ =>
      Γ.all fun ψ => decide (tag ψ = 2) && Formula.cb 0 (c1 ψ) &&
        decide (enc (c1 ψ) < l.length) && l.getD (enc (c1 ψ)) false :=
    Primrec.list_any (Primrec.list_map Primrec.snd (Line.primrec_conc.comp Primrec.snd).to₂)
      (hall.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hgood : Primrec₂ fun (l : List Bool) (p : List Line) =>
      valid p && (p.map Line.conc).any fun Γ => Γ.all fun ψ =>
        decide (tag ψ = 2) && Formula.cb 0 (c1 ψ) && decide (enc (c1 ψ) < l.length) &&
          l.getD (enc (c1 ψ)) false :=
    hand.comp (primrec_valid.comp Primrec.snd) hany
  have h3 : Primrec fun l : List Bool => (List.range l.length).any fun c =>
      ((Encodable.decode (α := List Line) c).map fun p =>
        valid p && (p.map Line.conc).any fun Γ => Γ.all fun ψ =>
          decide (tag ψ = 2) && Formula.cb 0 (c1 ψ) && decide (enc (c1 ψ) < l.length) &&
            l.getD (enc (c1 ψ)) false).getD false :=
    Primrec.list_any hrange (Primrec.option_getD.comp (Primrec.option_map
      (Primrec.decode.comp Primrec.snd) (hgood.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.const false)).to₂
  exact hor.comp (hor.comp h1 h2) h3

#print axioms Describability.primrec_checkH4

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem getD_pref (ω : Cantor) {n L : ℕ} (h : n < L) : (pref ω L).getD n false = ω n := by
  simp [pref, List.getD_eq_getElem?_getD, h]

#print axioms Describability.getD_pref

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
@[simp] theorem getElem?_getD_pref (ω : Cantor) {n L : ℕ} (h : n < L) :
    (pref ω L)[n]?.getD false = ω n := by
  simp [pref, h]

#print axioms Describability.getElem?_getD_pref

-- Auxiliary lemma for row H4 of Proposition 12; no separate counterpart in the paper (formalization tool).
theorem checkH4_iff (ω : Cantor) : ω ∉ H4 ↔ ∃ L, checkH4 (pref ω L) = true := by
  constructor
  · intro hω
    simp only [H4, Set.mem_ofPred_eq, not_and_or, not_forall] at hω
    rcases hω with ⟨n, hn, hωn⟩ | ⟨σ, hc, hσ⟩ | ⟨F, hF, hp⟩
    · refine ⟨n + 1, ?_⟩
      simp only [checkH4, Bool.or_eq_true, List.any_eq_true, List.mem_range, length_pref]
      left; left
      refine ⟨n, by omega, ?_⟩
      simp only [Bool.not_eq_false] at hωn
      simp [getElem?_getD_pref ω (show n < n + 1 by omega), hωn, (Formula.cb_iff 0 _).not.2 hn]
    · simp only [not_or, Bool.not_eq_true] at hσ
      have hlt : enc σ < enc (neg σ) := by simp [enc]; omega
      refine ⟨enc (neg σ) + 1, ?_⟩
      simp only [checkH4, Bool.or_eq_true, List.any_eq_true, List.mem_range, length_pref]
      left; right
      refine ⟨enc σ, by omega, ?_⟩
      simp [dec_enc, (Formula.cb_iff 0 _).2 hc,
        getElem?_getD_pref ω (show enc σ < enc (neg σ) + 1 by omega),
        getElem?_getD_pref ω (show enc (neg σ) < enc (neg σ) + 1 by omega), hσ.1, hσ.2]
    · simp only [not_not] at hp
      obtain ⟨p, hv, hm⟩ := hp
      refine ⟨Encodable.encode p + (F.map enc).sum + 1, ?_⟩
      simp only [checkH4, Bool.or_eq_true, List.any_eq_true, List.mem_range, length_pref]
      right
      refine ⟨Encodable.encode p, by omega, ?_⟩
      simp only [Encodable.encodek, Option.map_some, Option.getD_some, hv, Bool.true_and,
        List.any_eq_true, List.all_eq_true]
      refine ⟨F.map neg, hm, fun ψ hψ => ?_⟩
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hψ
      obtain ⟨hc, ht⟩ := hF τ hτ
      have hle : enc τ ≤ (F.map enc).sum := List.le_sum_of_mem (List.mem_map_of_mem hτ)
      have hl : enc τ < Encodable.encode p + (F.map enc).sum + 1 := by omega
      simp [(Formula.cb_iff 0 _).2 hc, hl, getElem?_getD_pref ω hl, ht]
  · rintro ⟨L, hL⟩ hω
    obtain ⟨hjunk, hcompl, hcons⟩ := hω
    simp only [checkH4, Bool.or_eq_true, List.any_eq_true, List.mem_range, length_pref] at hL
    rcases hL with (⟨n, hn, h⟩ | ⟨n, hn, h⟩) | ⟨c, hc, h⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', getD_pref ω hn] at h
      have : ¬ (Formula.dec n).ClosedBelow 0 := fun hc => by
        rw [← Formula.cb_iff] at hc; rw [hc] at h; exact Bool.noConfusion h.1
      rw [hjunk n this] at h; exact Bool.noConfusion h.2
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Formula.cb_iff] at h
      obtain ⟨⟨⟨hc, hl⟩, h1⟩, h2⟩ := h
      rw [getD_pref ω hn] at h1
      rw [getD_pref ω hl] at h2
      rcases hcompl _ hc with h3 | h3
      · rw [enc_dec] at h3; rw [h3] at h1; exact Bool.noConfusion h1
      · rw [h3] at h2; exact Bool.noConfusion h2
    · cases hd : Encodable.decode (α := List Line) c with
      | none => simp [hd] at h
      | some p =>
        simp only [hd, Option.map_some, Option.getD_some, Bool.and_eq_true, List.any_eq_true,
          List.all_eq_true] at h
        obtain ⟨hv, Γ, hΓ, hall⟩ := h
        refine hcons (Γ.map c1) (fun σ hσ => ?_) ⟨p, hv, ?_⟩
        · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hσ
          have := hall ψ hψ
          simp only [decide_eq_true_eq, Formula.cb_iff] at this
          obtain ⟨⟨⟨_, hc'⟩, hl⟩, hb⟩ := this
          exact ⟨hc', by rwa [getD_pref ω hl] at hb⟩
        · have : (Γ.map c1).map neg = Γ := by
            rw [List.map_map]
            conv_rhs => rw [← List.map_id Γ]
            refine List.map_congr_left fun ψ hψ => ?_
            have := hall ψ hψ
            simp only [decide_eq_true_eq] at this
            exact (tag_eq_neg this.1.1.1).symm
          rwa [this]

#print axioms Describability.checkH4_iff

/-- In the paper: Proposition 12, row H4, second column: H4 is a Π⁰₁ class, hence effectively
surely refutable ("the method says "yes" as long as it finds no violation"). -/
theorem H4_effSurelyRefutable : EffSurelyRefutable H4 :=
  ⟨checkH4, primrec_checkH4.to_comp, fun ω => checkH4_iff ω⟩

#print axioms Describability.H4_effSurelyRefutable

/-! ### From sure refutability to decision in the limit -/

/-- If a primitive recursive method surely refutes H, then H is both refutable in the limit and
verifiable in the limit ("this is sure refutation and also decision in the limit"). -/
theorem limit_of_surelyRefutable {H : Set Cantor} {M : List Bool → Bool} (hM : Primrec M)
    (hH : ∀ ω, ω ∉ H ↔ ∃ n, M (pref ω n) = true) :
    EffLimitRefutable H ∧ EffLimitVerifiable H := by
  let M' : List Bool → Bool := fun l => (List.range (l.length + 1)).any fun k => M (l.take k)
  have hM' : Primrec M' := Primrec.list_any (Primrec.list_range.comp
    (Primrec.succ.comp Primrec.list_length)) (hM.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)).to₂
  have key : ∀ ω t, M' (pref ω t) = true ↔ ∃ k ≤ t, M (pref ω k) = true := by
    intro ω t
    simp only [M', List.any_eq_true, List.mem_range, length_pref]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨k, by omega, by rwa [take_pref ω (by omega)] at h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨k, by omega, by rwa [take_pref ω hk]⟩
  refine ⟨⟨M', hM'.to_comp, fun ω => ?_⟩, ⟨fun l => !M' l, (Primrec.not.comp hM').to_comp, fun ω => ?_⟩⟩
  · rw [Set.mem_compl_iff, hH]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, fun t ht => (key ω t).2 ⟨n, ht, hn⟩⟩
    · rintro ⟨s, hs⟩; obtain ⟨k, -, hk⟩ := (key ω s).1 (hs s le_rfl); exact ⟨k, hk⟩
  · constructor
    · intro hω
      refine ⟨0, fun t _ => ?_⟩
      cases h : M' (pref ω t) with
      | false => show (!M' (pref ω t)) = true; rw [h]; rfl
      | true =>
        obtain ⟨k, -, hk⟩ := (key ω t).1 h
        exact absurd ((hH ω).2 ⟨k, hk⟩) (not_not.2 hω)
    · rintro ⟨s, hs⟩
      by_contra hω
      obtain ⟨n, hn⟩ := (hH ω).1 hω
      have : (!M' (pref ω (max s n))) = true := hs (max s n) (le_max_left _ _)
      rw [(key ω _).2 ⟨n, le_max_right _ _, hn⟩] at this
      exact Bool.noConfusion this

#print axioms Describability.limit_of_surelyRefutable

/-- In the paper: Proposition 12, row H4: H4 excludes all machines, is effectively surely
refutable, refutable in the limit and verifiable in the limit. -/
theorem prop12_H4 :
    ExcludesMachines H4 ∧ EffSurelyRefutable H4 ∧ EffLimitRefutable H4 ∧ EffLimitVerifiable H4 :=
  ⟨H4_excludes, H4_effSurelyRefutable,
    (limit_of_surelyRefutable primrec_checkH4 checkH4_iff).1,
    (limit_of_surelyRefutable primrec_checkH4 checkH4_iff).2⟩

#print axioms Describability.prop12_H4

end Describability
