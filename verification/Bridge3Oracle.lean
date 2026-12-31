import Bridge3Interactive

/-!
# Oracle judges: the specification and the repository

`Challenge3.lean` calls a function computable from x when a coherent computable functional outputs
its values from initial segments of x (`OracleComputableFrom`). The repository says that its graph
is Σ⁰₁ in x (`RecFn`). The two notions agree (`oracleComputableFrom_iff`). In the same way Σ¹₁
relative to x is defined by a tree computable from x in the specification, and by a computable
matrix with x as a parameter in the repository (`sigma11Rel_iff`).
-/

open Describability Describability.CantorSpace Describability.Interactive
open Describability.Oracle Describability.Normal

namespace Bridge3

section Relative

variable {β γ : Type} [Primcodable β] [Primcodable γ]

/-- The search behind the functional: the number m codes a candidate value and a use. -/
def search (D : β → γ → List ℕ → Bool) (b : β) (l : List ℕ) (m : ℕ) : Option γ :=
  (Encodable.decode (α := γ) m.unpair.1).bind fun c =>
    bif D b c (l.take m.unpair.2) then some c else none

/-- The search is computable. -/
theorem computable_search {D : β → γ → List ℕ → Bool}
    (hD : Computable fun p : β × γ × List ℕ => D p.1 p.2.1 p.2.2) :
    Computable fun p : β × List ℕ × ℕ => search D p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : β × List ℕ × ℕ => p.2.2.unpair :=
    (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)).to_comp
  have h1 : Computable fun p : β × List ℕ × ℕ => Encodable.decode (α := γ) p.2.2.unpair.1 :=
    Computable.decode.comp (Computable.fst.comp hm)
  have htk : Computable fun p : (β × List ℕ × ℕ) × γ => p.1.2.1.take p.1.2.2.unpair.2 :=
    (Primrec.list_take.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst)))) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have h2 : Computable₂ fun (p : β × List ℕ × ℕ) (c : γ) =>
      bif D p.1 c (p.2.1.take p.2.2.unpair.2) then some c else none :=
    Computable.cond (hD.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair Computable.snd htk))) (Computable.option_some.comp Computable.snd)
      (Computable.const none)
  exact Computable.option_bind h1 h2

#print axioms Bridge3.computable_search

/-- “Computable from x”: the functionals of the specification compute exactly the functions whose
graph is Σ⁰₁ in x. -/
theorem oracleComputableFrom_iff (x : NatBehaviour) (g : β → γ) :
    OracleComputableFrom x g ↔ RecFn x g := by
  classical
  simp only [OracleComputableFrom, Bridge.spec_natPrefix_eq]
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨fun b c σ => decide (Φ.run (σ, b) = some c), ?_, fun b c => ?_⟩
    · exact (Primrec.eq.decide.to_comp.comp (Φ.computable_run.comp (Computable.pair
        (Computable.snd.comp Computable.snd) Computable.fst))
        (Computable.option_some.comp (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
    · simp only [decide_eq_true_eq]
      constructor
      · rintro rfl; exact hΦ b
      · rintro ⟨L, hL⟩
        obtain ⟨k, hk⟩ := hΦ b
        have ext : ∀ {m n : ℕ}, m ≤ n → ∃ u, prefN x n = prefN x m ++ u := fun {m n} h =>
          ⟨(prefN x n).drop m, by
            conv_lhs => rw [← List.take_append_drop m (prefN x n), take_prefN x h]⟩
        rcases le_total L k with h | h
        · have := Φ.coherent _ _ b c (ext h) hL
          rw [hk] at this; exact Option.some.inj this
        · have := Φ.coherent _ _ b (g b) (ext h) hk
          rw [hL] at this; exact (Option.some.inj this).symm
  · rintro ⟨D, hD, hs⟩
    refine ⟨⟨fun p => Bridge.firstSome (search D p.2) p.1, ?_, ?_⟩, fun b => ?_⟩
    · exact ((Bridge.computable_firstSome (T := search D) (computable_search hD)).comp
        (Computable.pair Computable.snd Computable.fst)).of_eq fun _ => rfl
    · rintro s _ b c ⟨u, rfl⟩ h
      exact Bridge.firstSome_append _ s u c h
    · -- what is found is the value, and something is found
      have hsound : ∀ L m c, search D b (prefN x L |>.take m) m = some c → m ≤ L → g b = c := by
        intro L m c h hm
        simp only [search, Option.bind_eq_some_iff] at h
        obtain ⟨c', -, h⟩ := h
        cases hc : D b c' (((prefN x L).take m).take m.unpair.2) with
        | false => simp [hc] at h
        | true =>
          simp only [hc, Bool.cond_true, Option.some.injEq] at h
          subst h
          rw [take_prefN x hm, take_prefN x (Nat.unpair_right_le m)] at hc
          exact (hs b c').2 ⟨_, hc⟩
      obtain ⟨L, hL⟩ := (hs b (g b)).1 rfl
      let m := Nat.pair (Encodable.encode (g b)) L
      have hex : ∃ n, n ≤ m ∧ (search D b ((prefN x m).take n) n).isSome := by
        refine ⟨m, le_rfl, ?_⟩
        rw [take_prefN x le_rfl]
        have : (prefN x m).take L = prefN x L := take_prefN x (Nat.right_le_pair _ _)
        simp [search, m, this, hL]
      have hn := Nat.find_spec hex
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn.2
      refine ⟨m, (Bridge.firstSome_eq_some _ _ _).2 ⟨Nat.find hex, by simpa using hn.1, ?_,
        fun j hj => ?_⟩⟩
      · rw [hc, hsound _ _ _ hc hn.1]
      · have := Nat.find_min hex hj
        rw [not_and] at this
        simpa using this (hj.le.trans hn.1)

#print axioms Bridge3.oracleComputableFrom_iff

/-- Σ¹₁ relative to x. -/
theorem sigma11Rel_iff (x : NatBehaviour) (A : Set β) : Sigma11RelDefinable x A ↔ Sigma11In x A := by
  simp only [Sigma11RelDefinable, Bridge.spec_natPrefix_eq, oracleComputableFrom_iff]
  constructor
  · rintro ⟨T, ⟨D, hD, hs⟩, hT⟩
    -- h codes the branch y and the oracle x
    have hE : Computable fun p : (β × ℕ) × List ℕ × List ℕ => D (p.1.1, p.2.1) true p.2.2 :=
      hD.comp (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd)) (Computable.pair (Computable.const true)
          (Computable.snd.comp Computable.snd)))
    have hQ := S11.of_pi (op_two (γ := β × ℕ) (E := fun q s t => D (q.1, s) true t) hE
      (p := fun q => q.2) Computable.snd)
    let env : (ℕ → ℕ) → ℕ → ℕ := fun h k => h k.unpair.2
    have key := sigma11In_of_S11 (hQ.existsF.reindex (r := fun _ k => k.unpair.2)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) x
    convert key using 1
    ext b
    simp only [hT, hs, Set.mem_ofPred_eq]
    refine exists_congr fun y => forall_congr' fun n => exists_congr fun L => ?_
    have eY : (fun i => fcons y (env x) (Nat.pair 0 i)) = y := by funext i; simp [fcons]
    have eX : (fun i => fcons y (env x) (Nat.pair 1 i)) = x := by funext i; simp [fcons, env]
    change _ ↔ D (b, prefN (fun i => fcons y (env x) (Nat.pair 0 i)) n) true
      (prefN (fun i => fcons y (env x) (Nat.pair 1 i)) L) = true
    rw [eY, eX]
  · rintro ⟨B, hB, h⟩
    refine ⟨fun p => B p.1 (prefN x p.2.length) p.2, ⟨fun p b σ =>
      decide (p.2.length ≤ σ.length) && decide (B p.1 (σ.take p.2.length) p.2 = b), ?_, ?_⟩,
      fun b => by simp only [length_prefN, h]⟩
    · have hand : Computable₂ (fun a b : Bool => a && b) := (Primrec.dom_bool₂ _).to_comp
      have hl : Primrec fun p : (β × List ℕ) × Bool × List ℕ => p.1.2.length :=
        Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
      have hσ : Primrec fun p : (β × List ℕ) × Bool × List ℕ => p.2.2 :=
        Primrec.snd.comp Primrec.snd
      refine hand.comp (Primrec.nat_le.decide.comp hl (Primrec.list_length.comp hσ)).to_comp
        (Primrec.eq.decide.to_comp.comp (hB.comp (Computable.pair
          (Computable.fst.comp Computable.fst) (Computable.pair
            (Primrec.list_take.comp hl hσ).to_comp (Computable.snd.comp Computable.fst))))
          (Computable.fst.comp Computable.snd))
    · rintro ⟨b, l⟩ v
      simp only [Bool.and_eq_true, decide_eq_true_eq, length_prefN]
      constructor
      · intro hv
        exact ⟨l.length, le_rfl, by rw [take_prefN x le_rfl, hv]⟩
      · rintro ⟨L, hL, hv⟩
        rwa [take_prefN x hL] at hv

#print axioms Bridge3.sigma11Rel_iff

end Relative

/-- Hyperarithmetical in x. -/
theorem hyperarithmeticalIn_iff (x : NatBehaviour) (f : ℕ → ℕ) :
    HyperarithmeticalIn x f ↔ HyperarithmeticIn x f :=
  and_congr (sigma11Rel_iff x _) (sigma11Rel_iff x _)

#print axioms Bridge3.hyperarithmeticalIn_iff

/-- Verifiable with certainty by a judge computable from x. -/
theorem relCertainty_iff (x : NatBehaviour) (H : Set Behaviour) :
    RelVerifiesWithCertainty x H ↔ EffSurelyVerifiableRel x H := by
  simp only [RelVerifiesWithCertainty, oracleComputableFrom_iff, VerifiesWithCertainty,
    Bridge.boolPrefix_eq_prefN]
  rfl

#print axioms Bridge3.relCertainty_iff

/-- Verifiable in the limit by a judge computable from x. -/
theorem relLimit_iff (x : NatBehaviour) (H : Set Behaviour) :
    RelVerifiesInLimit x H ↔ EffLimitVerifiableRel x H := by
  simp only [RelVerifiesInLimit, oracleComputableFrom_iff, VerifiesInLimit, EventuallySaysYes,
    Bridge.boolPrefix_eq_prefN]
  rfl

#print axioms Bridge3.relLimit_iff

/-- Refutable with certainty by a judge computable from x. -/
theorem relRefutable_iff (x : NatBehaviour) (H : Set Behaviour) :
    RelRefutesWithCertainty x H ↔ EffSurelyRefutableRel x H :=
  relCertainty_iff x Hᶜ

#print axioms Bridge3.relRefutable_iff

/-- A witness format that is refutable with certainty relative to x. -/
theorem relRefutableFormat_iff (x : NatBehaviour) (f : ℕ → ℕ) :
    HasRelRefutableWitnessFormat x f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffSurelyRefutableRel x H := by
  simp only [HasRelRefutableWitnessFormat, oracleComputableFrom_iff, Bridge.spec_natPrefix_eq]
  exact exists_format_iff f (EffSurelyRefutableRel x)

#print axioms Bridge3.relRefutableFormat_iff

/-- A witness format that is verifiable in the limit relative to x. -/
theorem relLimitFormat_iff (x : NatBehaviour) (f : ℕ → ℕ) :
    HasRelLimitWitnessFormat x f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffLimitVerifiableRel x H := by
  simp only [HasRelLimitWitnessFormat, oracleComputableFrom_iff, Bridge.spec_natPrefix_eq]
  exact exists_format_iff f (EffLimitVerifiableRel x)

#print axioms Bridge3.relLimitFormat_iff

/-- Theorem 14 relative to x, for a reader without the oracle: the refutable formats. -/
theorem rel_format_refutable_iff (x f : ℕ → ℕ) :
    (∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧
      EffSurelyRefutableRel x H) ↔ HyperarithmeticIn x f :=
  ⟨fun ⟨Φ, H, ⟨h1, h2, h3⟩, h⟩ => thm14_rel_iff.2 ⟨Φ, H, ⟨RecFn.of_computable x h1, h2, h3⟩, Or.inl h⟩,
    format_of_hyperarithmeticIn⟩

#print axioms Bridge3.rel_format_refutable_iff

/-- Theorem 14 relative to x, for a reader without the oracle: the formats verifiable in the
limit. -/
theorem rel_format_limit_iff (x f : ℕ → ℕ) :
    (∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧
      EffLimitVerifiableRel x H) ↔ HyperarithmeticIn x f := by
  refine ⟨fun ⟨Φ, H, ⟨h1, h2, h3⟩, h⟩ =>
    thm14_rel_iff.2 ⟨Φ, H, ⟨RecFn.of_computable x h1, h2, h3⟩, Or.inr h⟩, fun hf => ?_⟩
  obtain ⟨Φ, H, h, hH⟩ := format_of_hyperarithmeticIn hf
  exact ⟨Φ, H, h, limitRel_of_refutableRel hH⟩

#print axioms Bridge3.rel_format_limit_iff

end Bridge3
