import Bridge6Index
import Bridge2cReindex

/-!
# The numbering of `Challenge6.lean` and that of the repository

`PhiComputes e` is the partial function of the register program with the number e; the repository uses the programs
`Nat.Partrec.Code` of Mathlib. There are computable translations in both directions (`exists_toCode`, `exists_ofCode`).
From these it follows that the W of the specification and that of the repository reduce to each other, and so do the two
versions of Kleene's O. For O this needs the recursion theorem, because the number of a program is part of a notation.
-/

open Part6
open Nat.Partrec (Code)

namespace Machine6

/-- The oracle that is zero everywhere. -/
def noOracle : Unit → ℕ → Option ℕ := fun _ _ => some 0

/-- The interpreter without an oracle, for `PhiComputes`. -/
theorem phi_iff (e n v : ℕ) : PhiComputes e n v ↔ ∃ k, chk noOracle (((), registerProgramAt e), n) k = some v :=
  run_iff_chk noOracle () _ n v

#print axioms Machine6.phi_iff

/-- A program has at most one value. -/
theorem phi_unique {e n v w : ℕ} (hv : PhiComputes e n v) (hw : PhiComputes e n w) : v = w := by
  obtain ⟨f, s, hs, rfl⟩ := hv
  obtain ⟨g, t, ht, rfl⟩ := hw
  have key : ∀ f a s t g, runRegisterMachineFuel (fun _ => some 0) f (registerProgramAt e) a = some s →
      runRegisterMachineFuel (fun _ => some 0) g (registerProgramAt e) a = some t → s = t := by
    intro f
    induction f with
    | zero => intro a s t g hs; simp [runRegisterMachineFuel] at hs
    | succ f ih =>
      intro a s t g hs ht
      cases g with
      | zero => simp [runRegisterMachineFuel] at ht
      | succ g =>
        rw [run_succ] at hs ht
        split_ifs at hs ht with h
        · exact Option.some.inj (hs.symm.trans ht)
        · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
          obtain ⟨b', hb', ht⟩ := Option.bind_eq_some_iff.1 ht
          cases Option.some.inj (hb.symm.trans hb')
          exact ih b s t g hs ht
  rw [key f _ s t g hs ht]

#print axioms Machine6.phi_unique

/-- From the register programs to the programs of Mathlib. -/
theorem exists_toCode : ∃ u : ℕ → ℕ, Computable u ∧ Function.Injective u ∧
    ∀ e n v, PhiComputes e n v ↔ v ∈ (Denumerable.ofNat Code (u e)).eval n := by
  have hc : Computable₂ fun (z k : ℕ) => chk noOracle (((), registerProgramAt z.unpair.1), z.unpair.2) k :=
    ((primrec_chk (G := noOracle) (.const (some 0))).comp (Primrec.pair (Primrec.pair (.const ())
      (primrec_programAt.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))) Primrec.snd).to_comp
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Partrec.rfindOpt hc))
  refine ⟨fun e => Encodable.encode (Code.curry c e),
    (Primrec.encode.comp (Code.primrec₂_curry.comp (.const c) .id)).to_comp,
    fun a b h => (Code.curry_inj (Encodable.encode_injective h)).2, fun e n v => ?_⟩
  rw [Denumerable.ofNat_encode, Code.eval_curry, hc]
  simp only [Nat.unpair_pair]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (phi_iff e n v).1 h
    have hd := Nat.rfindOpt_dom.2 ⟨k, v, hk⟩
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨j, hj⟩ := Nat.rfindOpt_spec hw
    rwa [phi_unique h ((phi_iff e n w).2 ⟨j, hj⟩)]
  · intro h
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec h
    exact (phi_iff e n v).2 ⟨k, hk⟩

#print axioms Machine6.exists_toCode

/-- Bounded computation of the program e with input n, for the state ⟨⟨n, e⟩, k⟩. -/
def tryU (σ : ℕ) : Option ℕ := Code.evaln σ.unpair.2 (Denumerable.ofNat Code σ.unpair.1.unpair.2) σ.unpair.1.unpair.1

/-- It is primitive recursive. -/
theorem primrec_tryU : Primrec tryU := by
  have h1 := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  exact Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.unpair).pair ((Primrec.ofNat Code).comp
    (Primrec.snd.comp h1))).pair (Primrec.fst.comp h1))

#print axioms Machine6.primrec_tryU

/-- The loop that searches for the end of a computation. -/
def loopU : Loop where
  init n e := Nat.pair (Nat.pair n e) 0
  act σ := if (tryU σ).isSome then 0 else 3
  idx _ := 0
  ora _ := 0
  step σ _ := Nat.pair σ.unpair.1 (σ.unpair.2 + 1)
  res σ := (tryU σ).getD 0
  init_prim := Primrec₂.natPair.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd) (.const 0)
  act_prim := .ite (Primrec.eq.comp (Primrec.option_isSome.comp primrec_tryU) (.const true)) (.const 0) (.const 3)
  idx_prim := .const 0
  ora_prim := .const 0
  step_prim := Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  res_prim := Primrec.option_getD.comp primrec_tryU (.const 0)

/-- From the programs of Mathlib to the register programs. -/
theorem exists_ofCode : ∃ t : ℕ → ℕ, Computable t ∧ Function.Injective t ∧
    ∀ e n v, PhiComputes (t e) n v ↔ v ∈ (Denumerable.ofNat Code e).eval n := by
  obtain ⟨fix, h⟩ := exists_prog_iff loopU
  refine ⟨fun e => Encodable.encode (prog fix e), (Primrec.encode.comp (primrec_prog fix)).to_comp,
    fun a b hab => prog_injective fix (Encodable.encode_injective hab), fun e n v => ?_⟩
  have ha : ∀ k, loopU.after (fun _ => 0) [] (loopU.init n e) k = (Nat.pair (Nat.pair n e) k, []) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => 
      rw [Loop.after, ih]
      by_cases hs : (tryU (Nat.pair (Nat.pair n e) k)).isSome <;> simp [Loop.next, loopU, emit, hs]
  have h0 : PhiComputes (Encodable.encode (prog fix e)) n v ↔ ∃ out fuel st, runRegisterMachineFuel
      (fun _ => some 0) fuel (prog fix e) (initialRegisterMachineState [] n) = some st ∧ st.registers 0 = v ∧
        st.output = out := by
    simp only [PhiComputes, programAt_encode]
    constructor
    · rintro ⟨f, s, h1, h2⟩; exact ⟨_, f, s, h1, h2, rfl⟩
    · rintro ⟨_, f, s, h1, h2, -⟩; exact ⟨f, s, h1, h2⟩
  have hev : ∀ k, tryU (Nat.pair (Nat.pair n e) k) = Code.evaln k (Denumerable.ofNat Code e) n := fun k => by
    simp [tryU]
  have h1 := fun out => h (fun _ => 0) e [] n v out
  simp only [ha] at h1
  rw [h0]
  constructor
  · rintro ⟨out, ho⟩
    obtain ⟨k, -, hk, hv, -⟩ := (h1 out).1 ho
    simp only [loopU, hev] at hk hv
    cases hx : Code.evaln k (Denumerable.ofNat Code e) n with
    | none => simp [hx] at hk
    | some x =>
      rw [hx] at hv
      obtain rfl : v = x := hv
      exact Code.evaln_sound hx
  · intro hv
    have hex : ∃ k, (Code.evaln k (Denumerable.ofNat Code e) n).isSome := by
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 hv
      exact ⟨k, by rw [Option.mem_def.1 hk]; rfl⟩
    classical
    refine ⟨[], (h1 []).2 ⟨Nat.find hex, fun j hj => ?_, ?_, ?_, rfl⟩⟩
    · simp only [loopU, hev, ite_eq_right (Nat.find_min hex hj)]; omega
    · simp only [loopU, hev, ite_eq_left (Nat.find_spec hex)]
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
      simp only [loopU, hev, hx, Option.getD_some]
      exact Part.mem_unique hv (Code.evaln_sound hx)

#print axioms Machine6.exists_ofCode

/-! ## The well-orderings -/

/-- If two programs of the two numberings compute the same function, one is in the W of the specification exactly if the
other is in the W of the repository. -/
theorem mem_W_iff {e e' : ℕ} (h : ∀ n v, PhiComputes e n v ↔ v ∈ (Denumerable.ofNat Code e').eval n) :
    e ∈ Part6.W ↔ e' ∈ Describability.W := by
  have hr : ∀ a b, ComputedRelation e a b ↔ Describability.relOf e' a b := fun a b => h _ _
  have h1 : IsTotalBinaryIndex e ↔ ∀ x, ∃ v, v ≤ 1 ∧ v ∈ (Denumerable.ofNat Code e').eval x := by
    refine forall_congr' fun x => ?_
    rw [h, h]
    constructor
    · rintro (h | h)
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, le_rfl, h⟩
    · rintro ⟨v, hv, h⟩
      interval_cases v
      · exact Or.inl h
      · exact Or.inr h
  show IsComputedWellOrdering e ↔ (_ ∧ _)
  rw [IsComputedWellOrdering, h1]
  refine and_congr_right fun _ => ?_
  simp only [RelationIsFieldSupported, ComputedField, Set.mem_ofPred_eq, hr, Describability.IsWellOrdering]
  set r := Describability.relOf e'
  constructor
  · rintro ⟨f, tot, anti, tr, least⟩
    refine ⟨f, fun a b hab hba => anti a b (f a b hab).1 (f a b hab).2 hab hba,
      fun a b c hab hbc => tr a b c (f a b hab).1 (f a b hab).2 (f b c hbc).2 hab hbc, tot, ?_⟩
    rw [WellFounded.wellFounded_iff_has_min]
    rintro s ⟨x, hx⟩
    by_cases hs : ∃ y ∈ s, r y y
    · obtain ⟨m, ⟨hm, hmm⟩, hl⟩ := least {y | y ∈ s ∧ r y y} hs fun y hy => hy.2
      exact ⟨m, hm, fun y hy ⟨hym, hne⟩ => hne (anti y m (f y m hym).1 hmm hym (hl y ⟨hy, (f y m hym).1⟩))⟩
    · exact ⟨x, hx, fun y _ ⟨hyx, _⟩ => hs ⟨x, hx, (f y x hyx).2⟩⟩
  · rintro ⟨f, anti, tr, tot, wf⟩
    refine ⟨f, tot, fun a b _ _ => anti a b, fun a b c _ _ _ => tr a b c, fun s hs hsub => ?_⟩
    obtain ⟨m, hm, hl⟩ := wf.has_min s hs
    refine ⟨m, hm, fun b hb => ?_⟩
    rcases tot m b (hsub hm) (hsub hb) with h | h
    · exact h
    · have : b = m := by_contra fun hne => hl b hb ⟨h, hne⟩
      exact this ▸ hsub hb

#print axioms Machine6.mem_W_iff

/-! ## Kleene's O, for any numbering -/

/-- O and <_O together, for a numbering φ (`φ e n v`: the program e has the value v at n), as in `Describability.OK`. -/
inductive OKg (φ : ℕ → ℕ → ℕ → Prop) : Option ℕ → ℕ → Prop
  | one : OKg φ none 1
  | succ {a : ℕ} : OKg φ none a → OKg φ none (2 ^ a)
  | succLt {a : ℕ} : OKg φ none a → OKg φ (some a) (2 ^ a)
  | succLtTrans {a b : ℕ} : OKg φ none a → OKg φ (some b) a → OKg φ (some b) (2 ^ a)
  | lim {e : ℕ} (f : ℕ → ℕ) : (∀ n, φ e n (f n)) →
      (∀ n, OKg φ none (f n)) → (∀ n, OKg φ (some (f n)) (f (n + 1))) → OKg φ none (3 * 5 ^ e)
  | limLt {e : ℕ} (f : ℕ → ℕ) (n : ℕ) : (∀ n, φ e n (f n)) →
      (∀ n, OKg φ none (f n)) → (∀ n, OKg φ (some (f n)) (f (n + 1))) → OKg φ (some (f n)) (3 * 5 ^ e)
  | limLtTrans {e : ℕ} (f : ℕ → ℕ) (n : ℕ) {b : ℕ} : (∀ n, φ e n (f n)) →
      (∀ n, OKg φ none (f n)) → (∀ n, OKg φ (some (f n)) (f (n + 1))) →
      OKg φ (some b) (f n) → OKg φ (some b) (3 * 5 ^ e)

/-- The numbering of Mathlib. -/
def codeNum (e n v : ℕ) : Prop := v ∈ (Denumerable.ofNat Code e).eval n

/-- For the numbering of Mathlib this is O of the repository. -/
theorem okg_code {o : Option ℕ} {x : ℕ} : OKg codeNum o x ↔ Describability.OK o x := by
  constructor
  · intro h
    induction h with
    | one => exact .one
    | succ _ ih => exact .succ ih
    | succLt _ ih => exact .succLt ih
    | succLtTrans _ _ ih1 ih2 => exact .succLtTrans ih1 ih2
    | lim f hf _ _ ih1 ih2 => exact .lim f hf ih1 ih2
    | limLt f n hf _ _ ih1 ih2 => exact .limLt f n hf ih1 ih2
    | limLtTrans f n hf _ _ _ ih1 ih2 ih3 => exact .limLtTrans f n hf ih1 ih2 ih3
  · intro h
    induction h with
    | one => exact .one
    | succ _ ih => exact .succ ih
    | succLt _ ih => exact .succLt ih
    | succLtTrans _ _ ih1 ih2 => exact .succLtTrans ih1 ih2
    | lim f hf _ _ ih1 ih2 => exact .lim f hf ih1 ih2
    | limLt f n hf _ _ ih1 ih2 => exact .limLt f n hf ih1 ih2
    | limLtTrans f n hf _ _ _ ih1 ih2 ih3 => exact .limLtTrans f n hf ih1 ih2 ih3

#print axioms Machine6.okg_code

/-- <_O is transitive. -/
theorem okg_trans {φ : ℕ → ℕ → ℕ → Prop} {c b a : ℕ} (h1 : OKg φ (some c) b) (h2 : OKg φ (some b) a) :
    OKg φ (some c) a := by
  have key : ∀ o x, OKg φ o x → ∀ b, o = some b → OKg φ (some c) b → OKg φ (some c) x := by
    intro o x h
    induction h with
    | one => intro b h; exact nomatch h
    | succ => intro b h; exact nomatch h
    | lim => intro b h; exact nomatch h
    | succLt ha => intro b h hc; cases h; exact .succLtTrans ha hc
    | succLtTrans ha _ _ ih => intro b h hc; exact .succLtTrans ha (ih b h hc)
    | limLt f n hf h1 h2 => intro b h hc; cases h; exact .limLtTrans f n hf h1 h2 hc
    | limLtTrans f n hf h1 h2 _ _ _ ih => intro b h hc; exact .limLtTrans f n hf h1 h2 (ih b h hc)
  exact key _ _ h2 b rfl h1

#print axioms Machine6.okg_trans

/-- The inductive relation is a notation system in the sense of the specification. -/
def okgSystem : KleeneNotationSystem where
  carrier := {x | OKg PhiComputes none x}
  less a b := OKg PhiComputes (some a) b
  one := .one
  successor _ h := ⟨.succ h, .succLt h⟩
  limit e hv hs := by
    choose f hf hO using hv
    have h2 : ∀ n, OKg PhiComputes (some (f n)) (f (n + 1)) := fun n => hs n _ _ (hf n) (hf (n + 1))
    exact ⟨.lim f hf hO h2, fun n a ha => phi_unique (hf n) ha ▸ .limLt f n hf hO h2⟩
  transitive _ _ _ := okg_trans

/-- O of the specification, the intersection of all systems, is the inductively defined set; the same for the
relation. -/
theorem kleeneO_iff (x : ℕ) : (x ∈ Part6.KleeneO ↔ OKg PhiComputes none x) ∧
    ∀ b, KleeneOLess b x ↔ OKg PhiComputes (some b) x := by
  have key : ∀ (S : KleeneNotationSystem) o x, OKg PhiComputes o x →
      (o = none → x ∈ S.carrier) ∧ ∀ b, o = some b → S.less b x := by
    intro S o x hx
    induction hx with
    | one => exact ⟨fun _ => S.one, fun _ h => nomatch h⟩
    | succ _ ih => exact ⟨fun _ => (S.successor _ (ih.1 rfl)).1, fun _ h => nomatch h⟩
    | succLt _ ih => exact ⟨fun h => (nomatch h), fun b hb => by cases hb; exact (S.successor _ (ih.1 rfl)).2⟩
    | succLtTrans _ _ ih1 ih2 => exact ⟨fun h => (nomatch h), fun b hb => by
        cases hb; exact S.transitive _ _ _ (ih2.2 _ rfl) (S.successor _ (ih1.1 rfl)).2⟩
    | @lim e f hf _ _ ih1 ih2 =>
      have hl := S.limit e (fun n => ⟨f n, hf n, (ih1 n).1 rfl⟩) fun n a b ha hb => by
        rw [phi_unique ha (hf n), phi_unique hb (hf (n + 1))]; exact (ih2 n).2 _ rfl
      exact ⟨fun _ => hl.1, fun _ h => nomatch h⟩
    | @limLt e f n hf _ _ ih1 ih2 =>
      have hl := S.limit e (fun n => ⟨f n, hf n, (ih1 n).1 rfl⟩) fun n a b ha hb => by
        rw [phi_unique ha (hf n), phi_unique hb (hf (n + 1))]; exact (ih2 n).2 _ rfl
      exact ⟨fun h => (nomatch h), fun b hb => by cases hb; exact hl.2 n _ (hf n)⟩
    | @limLtTrans e f n _ hf _ _ _ ih1 ih2 ih3 =>
      have hl := S.limit e (fun n => ⟨f n, hf n, (ih1 n).1 rfl⟩) fun n a b ha hb => by
        rw [phi_unique ha (hf n), phi_unique hb (hf (n + 1))]; exact (ih2 n).2 _ rfl
      exact ⟨fun h => (nomatch h), fun b hb => by
        cases hb; exact S.transitive _ _ _ (ih3.2 _ rfl) (hl.2 n _ (hf n))⟩
  exact ⟨⟨fun h => h okgSystem, fun h S => (key S _ _ h).1 rfl⟩,
    fun b => ⟨fun h => h okgSystem, fun h S => (key S _ _ h).2 b rfl⟩⟩

#print axioms Machine6.kleeneO_iff

/-! ## Translating notations from one numbering to another -/

/-- What a translation of notations has to do. T translates the programs of the sequences. -/
structure Translation (φ ψ : ℕ → ℕ → ℕ → Prop) (g T : ℕ → ℕ) : Prop where
  one : g 1 = 1
  succ : ∀ a, a ≠ 0 → g (2 ^ a) = 2 ^ g a
  lim : ∀ e, g (3 * 5 ^ e) = 3 * 5 ^ T e
  junk : ∀ x, x = 1 ∨ (∃ a, a ≠ 0 ∧ x = 2 ^ a) ∨ (∃ e, x = 3 * 5 ^ e) ∨ g x = 5
  inj : Function.Injective T
  seq : ∀ e n w, ψ (T e) n w ↔ ∃ v, φ e n v ∧ w = g v

/-- Powers of two and the numbers 3·5^e are different. -/
theorem two_ne_lim (a e : ℕ) : 2 ^ a ≠ 3 * 5 ^ e := fun h => by
  have h1 : 3 ∣ 2 ^ a := h ▸ Dvd.intro _ rfl
  have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h1)
  omega

#print axioms Machine6.two_ne_lim

/-- The number 5 is neither. -/
theorem five_ne (a e : ℕ) : 5 ≠ 2 ^ a ∧ 5 ≠ 3 * 5 ^ e := by
  constructor
  · intro h
    have h1 : 5 ∣ 2 ^ a := h ▸ dvd_rfl
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h1
    omega
  · intro h
    have : 3 ∣ 5 := h ▸ Dvd.intro _ rfl
    omega

#print axioms Machine6.five_ne

variable {φ ψ : ℕ → ℕ → ℕ → Prop} {g T : ℕ → ℕ}

/-- Zero is not a notation. -/
theorem okg_ne_zero {a : ℕ} (h : OKg φ none a) : a ≠ 0 := by
  cases h <;> positivity

#print axioms Machine6.okg_ne_zero

/-- A translation is never zero. -/
theorem Translation.ne_zero (h : Translation φ ψ g T) (x : ℕ) : g x ≠ 0 := by
  rcases h.junk x with rfl | ⟨a, ha, rfl⟩ | ⟨e, rfl⟩ | h5
  · rw [h.one]; omega
  · rw [h.succ a ha]; positivity
  · rw [h.lim]; positivity
  · omega

#print axioms Machine6.Translation.ne_zero

/-- Inverting the translation at 1. -/
theorem Translation.eq_one (h : Translation φ ψ g T) {x : ℕ} (hx : g x = 1) : x = 1 := by
  rcases h.junk x with rfl | ⟨a, ha, rfl⟩ | ⟨e, rfl⟩ | h5
  · rfl
  · rw [h.succ a ha] at hx
    exact absurd (Nat.pow_eq_one.1 hx) (by simp [h.ne_zero a])
  · rw [h.lim] at hx; omega
  · omega

#print axioms Machine6.Translation.eq_one

/-- Inverting the translation at a power of two. -/
theorem Translation.eq_two (h : Translation φ ψ g T) {x a' : ℕ} (ha' : a' ≠ 0) (hx : g x = 2 ^ a') :
    ∃ a, a ≠ 0 ∧ x = 2 ^ a ∧ g a = a' := by
  rcases h.junk x with rfl | ⟨a, ha, rfl⟩ | ⟨e, rfl⟩ | h5
  · rw [h.one] at hx
    exact absurd (Nat.pow_eq_one.1 hx.symm) (by simp [ha'])
  · rw [h.succ a ha] at hx
    exact ⟨a, ha, rfl, Nat.pow_right_injective le_rfl hx⟩
  · rw [h.lim] at hx; exact absurd hx.symm (two_ne_lim _ _)
  · exact absurd (h5.symm.trans hx) (five_ne a' 0).1

#print axioms Machine6.Translation.eq_two

/-- Inverting the translation at a limit. -/
theorem Translation.eq_lim (h : Translation φ ψ g T) {x e' : ℕ} (hx : g x = 3 * 5 ^ e') :
    ∃ e, x = 3 * 5 ^ e ∧ T e = e' := by
  rcases h.junk x with rfl | ⟨a, ha, rfl⟩ | ⟨e, rfl⟩ | h5
  · rw [h.one] at hx; omega
  · rw [h.succ a ha] at hx; exact absurd hx (two_ne_lim _ _)
  · rw [h.lim] at hx
    exact ⟨e, rfl, Nat.pow_right_injective (by omega : 2 ≤ 5) (Nat.eq_of_mul_eq_mul_left (by omega) hx)⟩
  · exact absurd (h5.symm.trans hx) (five_ne 0 e').2

#print axioms Machine6.Translation.eq_lim

/-- On notations the translation is injective. -/
theorem Translation.inj_on (h : Translation φ ψ g T) {a : ℕ} (ha : OKg φ none a) : ∀ b, g b = g a → b = a := by
  generalize ho : (none : Option ℕ) = o at ha
  induction ha with
  | one => intro b hb; rw [h.one] at hb; exact h.eq_one hb
  | succ ha ih =>
    intro b hb
    rw [h.succ _ (okg_ne_zero ha)] at hb
    obtain ⟨c, _, rfl, hc'⟩ := h.eq_two (h.ne_zero _) hb
    rw [ih rfl c hc']
  | lim _ _ _ _ _ _ =>
    intro b hb
    rw [h.lim] at hb
    obtain ⟨e, rfl, he⟩ := h.eq_lim hb
    rw [h.inj he]
  | _ => exact nomatch ho

#print axioms Machine6.Translation.inj_on

/-- The translation takes notations to notations, and preserves the ordering. -/
theorem Translation.map (h : Translation φ ψ g T) {o : Option ℕ} {x : ℕ} (hx : OKg φ o x) :
    OKg ψ (o.map g) (g x) := by
  induction hx with
  | one => rw [h.one]; exact .one
  | succ ha ih => rw [h.succ _ (okg_ne_zero ha)]; exact .succ ih
  | succLt ha ih => rw [h.succ _ (okg_ne_zero ha)]; exact .succLt ih
  | succLtTrans ha _ ih1 ih2 => rw [h.succ _ (okg_ne_zero ha)]; exact .succLtTrans ih1 ih2
  | lim f hf _ _ ih1 ih2 =>
    rw [h.lim]; exact .lim (fun n => g (f n)) (fun n => (h.seq _ _ _).2 ⟨_, hf n, rfl⟩) ih1 ih2
  | limLt f n hf _ _ ih1 ih2 =>
    rw [h.lim]; exact .limLt (fun n => g (f n)) n (fun n => (h.seq _ _ _).2 ⟨_, hf n, rfl⟩) ih1 ih2
  | limLtTrans f n hf _ _ _ ih1 ih2 ih3 =>
    rw [h.lim]; exact .limLtTrans (fun n => g (f n)) n (fun n => (h.seq _ _ _).2 ⟨_, hf n, rfl⟩) ih1 ih2 ih3

#print axioms Machine6.Translation.map

/-- And only notations go to notations. -/
theorem Translation.comap (h : Translation φ ψ g T) {o : Option ℕ} {y : ℕ} (hy : OKg ψ o y) :
    ∀ x, y = g x → (o = none → OKg φ none x) ∧ ∀ b, o = some (g b) → OKg φ (some b) x := by
  -- a sequence of notations of ψ comes from a sequence of notations of φ
  have back : ∀ {e} {f : ℕ → ℕ}, (∀ n, ψ (T e) n (f n)) →
      (∀ n x, f n = g x → ((none : Option ℕ) = none → OKg φ none x) ∧ ∀ b, (none : Option ℕ) = some (g b) → OKg φ (some b) x) →
      (∀ n x, f (n + 1) = g x → (some (f n) = none → OKg φ none x) ∧
        ∀ b, some (f n) = some (g b) → OKg φ (some b) x) →
      ∃ v : ℕ → ℕ, (∀ n, φ e n (v n)) ∧ (∀ n, f n = g (v n)) ∧ (∀ n, OKg φ none (v n)) ∧
        ∀ n, OKg φ (some (v n)) (v (n + 1)) := by
    intro e f hf h1 h2
    choose v hv hg using fun n => (h.seq e n (f n)).1 (hf n)
    exact ⟨v, hv, hg, fun n => (h1 n _ (hg n)).1 rfl, fun n => (h2 n _ (hg (n + 1))).2 _ (by rw [hg n])⟩
  induction hy with
  | one => intro x hx; rw [h.eq_one hx.symm]; exact ⟨fun _ => .one, fun _ h => nomatch h⟩
  | succ ha ih =>
    intro x hx
    obtain ⟨a, _, rfl, hga⟩ := h.eq_two (okg_ne_zero ha) hx.symm
    exact ⟨fun _ => .succ ((ih a hga.symm).1 rfl), fun _ h => nomatch h⟩
  | succLt ha ih =>
    intro x hx
    obtain ⟨a, _, rfl, hga⟩ := h.eq_two (okg_ne_zero ha) hx.symm
    have hO := (ih a hga.symm).1 rfl
    refine ⟨fun h => (nomatch h), fun b hb => ?_⟩
    rw [h.inj_on hO b (by rw [hga]; exact (Option.some.inj hb).symm)]
    exact .succLt hO
  | succLtTrans ha _ ih1 ih2 =>
    intro x hx
    obtain ⟨a, _, rfl, hga⟩ := h.eq_two (okg_ne_zero ha) hx.symm
    exact ⟨fun h => (nomatch h), fun b hb => .succLtTrans ((ih1 a hga.symm).1 rfl) ((ih2 a hga.symm).2 b hb)⟩
  | lim f hf _ _ ih1 ih2 =>
    intro x hx
    obtain ⟨e, rfl, rfl⟩ := h.eq_lim hx.symm
    obtain ⟨v, hv, -, h1, h2⟩ := back hf ih1 ih2
    exact ⟨fun _ => .lim v hv h1 h2, fun _ h => nomatch h⟩
  | limLt f n hf _ _ ih1 ih2 =>
    intro x hx
    obtain ⟨e, rfl, rfl⟩ := h.eq_lim hx.symm
    obtain ⟨v, hv, hg, h1, h2⟩ := back hf ih1 ih2
    refine ⟨fun h => (nomatch h), fun b hb => ?_⟩
    rw [h.inj_on (h1 n) b (by rw [← hg n]; exact (Option.some.inj hb).symm)]
    exact .limLt v n hv h1 h2
  | limLtTrans f n hf _ _ _ ih1 ih2 ih3 =>
    intro x hx
    obtain ⟨e, rfl, rfl⟩ := h.eq_lim hx.symm
    obtain ⟨v, hv, hg, h1, h2⟩ := back hf ih1 ih2
    exact ⟨fun h => (nomatch h), fun b hb => .limLtTrans v n hv h1 h2 ((ih3 _ (hg n)).2 b hb)⟩

#print axioms Machine6.Translation.comap

/-- So the translation is a reduction of one O to the other. -/
theorem Translation.iff (h : Translation φ ψ g T) (x : ℕ) : OKg φ none x ↔ OKg ψ none (g x) :=
  ⟨h.map, fun hx => (h.comap hx x rfl).1 rfl⟩

#print axioms Machine6.Translation.iff

/-! ## A computable translation, by the recursion theorem -/

/-- The exponent of a power of two. -/
def lg (n : ℕ) : ℕ := Nat.findGreatest (fun a => 2 ^ a = n) n

/-- The exponent of a limit notation. -/
def lm (n : ℕ) : ℕ := Nat.findGreatest (fun e => 3 * 5 ^ e = n) n

/-- It is the exponent. -/
theorem lg_pow (a : ℕ) : lg (2 ^ a) = a :=
  Nat.pow_right_injective le_rfl (Nat.findGreatest_spec (P := fun b => 2 ^ b = 2 ^ a) Nat.lt_two_pow_self.le rfl)

#print axioms Machine6.lg_pow

/-- It is the exponent. -/
theorem lm_pow (e : ℕ) : lm (3 * 5 ^ e) = e := by
  have hle : e ≤ 3 * 5 ^ e := (Nat.lt_pow_self (by omega : 1 < 5)).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have := Nat.findGreatest_spec (P := fun b => 3 * 5 ^ b = 3 * 5 ^ e) hle rfl
  exact Nat.pow_right_injective (by omega : 2 ≤ 5) (Nat.eq_of_mul_eq_mul_left (by omega) this)

#print axioms Machine6.lm_pow

/-- One value of the translation from the earlier ones; S translates the programs. -/
def tstep (S : ℕ → ℕ) (l : List ℕ) : ℕ :=
  if l.length = 1 then 1
  else if 2 ^ lg l.length = l.length then 2 ^ l.getD (lg l.length) 0
  else if 3 * 5 ^ lm l.length = l.length then 3 * 5 ^ S (lm l.length)
  else 5

/-- The list of the first n values. -/
def tlist (S : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => tlist S n ++ [tstep S (tlist S n)]

/-- The translation. -/
def tr (S : ℕ → ℕ) (n : ℕ) : ℕ := tstep S (tlist S n)

/-- The list contains the values. -/
theorem tlist_eq (S : ℕ → ℕ) (n : ℕ) : tlist S n = (List.range n).map (tr S) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tlist, List.range_succ, List.map_append, ← ih]; rfl

#print axioms Machine6.tlist_eq

/-- The equations of the translation. -/
theorem tr_eqs (S : ℕ → ℕ) : tr S 1 = 1 ∧ (∀ a, a ≠ 0 → tr S (2 ^ a) = 2 ^ tr S a) ∧
    (∀ e, tr S (3 * 5 ^ e) = 3 * 5 ^ S e) ∧
    ∀ x, x = 1 ∨ (∃ a, a ≠ 0 ∧ x = 2 ^ a) ∨ (∃ e, x = 3 * 5 ^ e) ∨ tr S x = 5 := by
  have hl : ∀ n, (tlist S n).length = n := fun n => by simp [tlist_eq]
  refine ⟨by simp [tr, tstep, hl], fun a ha => ?_, fun e => ?_, fun x => ?_⟩
  · have h1 : 2 ^ a ≠ 1 := fun h => ha (by simpa using h)
    have h2 : a < 2 ^ a := Nat.lt_two_pow_self
    rw [tr, tstep, hl, ite_eq_right h1, lg_pow, ite_eq_left rfl, tlist_eq]
    simp [h2]
  · have h1 : 3 * 5 ^ e ≠ 1 := by omega
    rw [tr, tstep, hl, ite_eq_right h1, ite_eq_right (two_ne_lim _ _), lm_pow, ite_eq_left rfl]
  · by_cases h1 : x = 1
    · exact Or.inl h1
    · by_cases h2 : 2 ^ lg x = x
      · exact Or.inr (Or.inl ⟨lg x, fun h0 => h1 (by rw [← h2, h0]; rfl), h2.symm⟩)
      · by_cases h3 : 3 * 5 ^ lm x = x
        · exact Or.inr (Or.inr (Or.inl ⟨_, h3.symm⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rw [tr, tstep, hl, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

#print axioms Machine6.tr_eqs

/-- The translation is computable, also in a parameter of S. -/
theorem computable_tr {S : ℕ → ℕ → ℕ} (hS : Computable₂ S) : Computable₂ fun c n => tr (S c) n := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hlg : Primrec lg := Primrec.nat_findGreatest .id (Primrec.eq.comp (hpow.comp (.const 2) .snd) .fst)
  have hlm : Primrec lm := Primrec.nat_findGreatest .id
    (Primrec.eq.comp (Primrec.nat_mul.comp (.const 3) (hpow.comp (.const 5) .snd)) .fst)
  have hlen : Primrec fun p : ℕ × List ℕ => p.2.length := Primrec.list_length.comp .snd
  have h1 : Computable₂ fun (c : ℕ) (l : List ℕ) => tstep (S c) l := by
    have b1 : Primrec fun p : ℕ × List ℕ => decide (p.2.length = 1) := Primrec.eq.decide.comp hlen (.const 1)
    have b2 : Primrec fun p : ℕ × List ℕ => decide (2 ^ lg p.2.length = p.2.length) :=
      Primrec.eq.decide.comp (hpow.comp (.const 2) (hlg.comp hlen)) hlen
    have b3 : Primrec fun p : ℕ × List ℕ => decide (3 * 5 ^ lm p.2.length = p.2.length) :=
      Primrec.eq.decide.comp (Primrec.nat_mul.comp (.const 3) (hpow.comp (.const 5) (hlm.comp hlen))) hlen
    refine (Computable.cond b1.to_comp (.const 1) (Computable.cond b2.to_comp
      (hpow.comp (.const 2) ((Primrec.list_getD 0).comp .snd (hlg.comp hlen))).to_comp
      (Computable.cond b3.to_comp ((Primrec.nat_mul.comp (.const 3) (hpow.comp (.const 5) .id)).to_comp.comp
        (hS.comp .fst (hlm.comp hlen).to_comp)) (.const 5)))).of_eq fun p => ?_
    simp only [tstep, Bool.cond_decide, id]
  refine Computable.nat_strong_rec _ (g := fun c l => some (tstep (S c) l)) (Computable.option_some.comp h1) ?_
  intro c n
  rw [← tlist_eq]
  rfl

#print axioms Machine6.computable_tr

/-- If the programs of φ can be translated into Mathlib's and Mathlib's, injectively, into those of ψ, then there is a
computable translation of notations. The number of a sequence of translated notations contains the program of the
translation itself; it exists by Kleene's recursion theorem. -/
theorem exists_translation {u t : ℕ → ℕ} (hu : Computable u) (ht : Computable t) (hti : Function.Injective t)
    (hφ : ∀ e n v, φ e n v ↔ v ∈ (Denumerable.ofNat Code (u e)).eval n)
    (hψ : ∀ e n v, ψ (t e) n v ↔ v ∈ (Denumerable.ofNat Code e).eval n) :
    ∃ g T, Computable g ∧ Translation φ ψ g T := by
  -- the program z = ⟨c, e⟩: the sequence of the program e of φ, then the program c
  have hF : Partrec fun w : ℕ => ((Denumerable.ofNat Code (u w.unpair.1.unpair.2)).eval w.unpair.2).bind
      fun v => (Denumerable.ofNat Code w.unpair.1.unpair.1).eval v := by
    have h1 : Computable fun w : ℕ => w.unpair.1.unpair := Computable.unpair.comp (Computable.fst.comp .unpair)
    refine (Code.eval_part.comp ((Computable.ofNat Code).comp (hu.comp (Computable.snd.comp h1)))
      (Computable.snd.comp .unpair)).bind ?_
    exact Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp (h1.comp .fst))) .snd
  obtain ⟨U, hU⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF)
  let S : ℕ → ℕ → ℕ := fun c e => t (Encodable.encode (Code.curry U (Nat.pair c e)))
  have hS : Computable₂ S := ht.comp (Primrec.encode.comp (Code.primrec₂_curry.comp (.const U)
    (Primrec₂.natPair.comp .fst .snd))).to_comp
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c n => Part.some (tr (S (Encodable.encode c)) n))
    ((computable_tr hS).comp (Computable.encode.comp .fst) .snd).partrec
  let g := tr (S (Encodable.encode c))
  obtain ⟨e1, e2, e3, e4⟩ := tr_eqs (S (Encodable.encode c))
  refine ⟨g, S (Encodable.encode c), (computable_tr hS).comp (.const _) .id, e1, e2, e3, e4, fun a b h => ?_,
    fun e n w => ?_⟩
  · have h1 := (Code.curry_inj (Encodable.encode_injective (hti h))).2
    simpa using congrArg (fun z => z.unpair.2) h1
  · change ψ (t _) n w ↔ _
    rw [hψ, Denumerable.ofNat_encode, Code.eval_curry, hU]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, hc, Part.mem_bind_iff, Part.mem_some_iff, hφ, g]

#print axioms Machine6.exists_translation

end Machine6
