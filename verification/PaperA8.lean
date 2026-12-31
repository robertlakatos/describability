import Bridge2Diagram

/-!
# Appendix A.8 and the paragraph after Theorem 17, compared with the repository

`blind-spec-feedback-2.md` quotes the definitions of Appendix A.8 (“Standard notions”) and the new
wording of the paragraph after Theorem 17. Where the repository uses another form of the same
notion, this file proves that the two are equivalent. The definitions here follow the sentences of
the paper; they are not used anywhere else.

Notions of A.8 for which the repository's definition says the same thing in the same form, so that
nothing is to be proved: machine using randomness (`CantorSpace.Produces`), complexity
(`Chaitin.Optimal`, `Chaitin.KCof`, `Chaitin.FormalSystemOf`), Π₁ sentence (`IsPi1`), indices of
programs (Mathlib's `Nat.Partrec.Code`). For the language and Peano arithmetic the bridges are
`Bridge2.holds_PA_iff` (the axioms) and, in the repository, `PAEquiv1`–`PAEquiv5` (the calculus).
-/

open MeasureTheory Set
open Nat.Partrec (Code)
open Describability Describability.Interactive Describability.Hyper

namespace PaperA8

/-! ## Computable law: “a quotient of two integers” -/

/-- “A program gives the probability of every finite initial segment as a quotient of two
integers.” (Appendix A.8) -/
def IntComputableLaw (ν : Measure CantorSpace.Cantor) : Prop :=
  ∃ P : List Bool → ℤ × ℤ, Computable P ∧
    ∀ w, (P w).2 ≠ 0 ∧ ν.real (CantorSpace.cyl w) = ((P w).1 : ℝ) / (P w).2

/-- The absolute value of an integer is computable. -/
theorem primrec_natAbs : Primrec Int.natAbs := by
  have h : Primrec fun z : ℤ => if Encodable.encode z % 2 = 0 then Encodable.encode z / 2
      else Encodable.encode z / 2 + 1 :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    have : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [this]; simp
  | negSucc n =>
    have : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [this, if_neg (by omega)]
    show _ = n + 1
    omega

#print axioms PaperA8.primrec_natAbs

/-- The embedding of the natural numbers in the integers is computable. -/
theorem primrec_natCast : Primrec fun n : ℕ => (n : ℤ) := by
  refine ((Primrec.ofNat ℤ).comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq
    fun n => ?_
  have : Encodable.encode (n : ℤ) = 2 * n := rfl
  rw [id, ← this, Denumerable.ofNat_encode]

#print axioms PaperA8.primrec_natCast

/-- Computable law: with integers, as in the paper, and with natural numbers, as in the
repository, the same laws are computable. -/
theorem computableLaw_iff (ν : Measure CantorSpace.Cantor) :
    IntComputableLaw ν ↔ CantorSpace.ComputableLaw ν := by
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨fun w => ((P w).1.natAbs, (P w).2.natAbs),
      (primrec_natAbs.to_comp.comp (Computable.fst.comp hP)).pair
        (primrec_natAbs.to_comp.comp (Computable.snd.comp hP)),
      fun w => ⟨Int.natAbs_ne_zero.2 (h w).1, ?_⟩⟩
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← abs_div, ← (h w).2,
      abs_of_nonneg measureReal_nonneg]
  · rintro ⟨P, hP, h⟩
    refine ⟨fun w => ((P w).1, (P w).2), (primrec_natCast.to_comp.comp (Computable.fst.comp hP)).pair
      (primrec_natCast.to_comp.comp (Computable.snd.comp hP)), fun w => ⟨?_, ?_⟩⟩
    · exact Int.natCast_ne_zero.2 (h w).1
    · simpa using (h w).2

#print axioms PaperA8.computableLaw_iff

/-! ## Kleene's O: “the smallest system of notations with the following properties” -/

/-- The properties listed in Appendix A.8, for a set A and a relation r (r b a: b <_O a). -/
structure IsNotationSystem (A : Set ℕ) (r : ℕ → ℕ → Prop) : Prop where
  one : 1 ∈ A
  succ : ∀ a ∈ A, 2 ^ a ∈ A ∧ r a (2 ^ a)
  lim : ∀ (e : ℕ) (f : ℕ → ℕ), (∀ n, f n ∈ (Denumerable.ofNat Code e).eval n) →
    (∀ n, f n ∈ A ∧ r (f n) (f (n + 1))) → 3 * 5 ^ e ∈ A ∧ ∀ n, r (f n) (3 * 5 ^ e)
  trans : ∀ a b c, r a b → r b c → r a c

/-- <_O of the repository is transitive. -/
theorem ltO_trans {c b a : ℕ} (h1 : ltO c b) (h2 : ltO b a) : ltO c a := by
  have key : ∀ o x, OK o x → ∀ b, o = some b → ltO c b → ltO c x := by
    intro o x h
    induction h with
    | one => intro b h; exact nomatch h
    | succ => intro b h; exact nomatch h
    | lim => intro b h; exact nomatch h
    | succLt ha =>
      intro b h hc; cases h; exact OK.succLtTrans ha hc
    | succLtTrans ha _ _ ih => intro b h hc; exact OK.succLtTrans ha (ih b h hc)
    | limLt f n hf h1 h2 =>
      intro b h hc; cases h; exact OK.limLtTrans f n hf h1 h2 hc
    | limLtTrans f n hf h1 h2 _ _ _ ih => intro b h hc; exact OK.limLtTrans f n hf h1 h2 (ih b h hc)
  exact key _ _ h2 b rfl h1

#print axioms PaperA8.ltO_trans

/-- Kleene's O of the repository, with its relation, is a system with the listed properties … -/
theorem isNotationSystem_O : IsNotationSystem KleeneO ltO where
  one := OK.one
  succ _ h := ⟨OK.succ h, OK.succLt h⟩
  lim _ f hf h := ⟨OK.lim f hf (fun n => (h n).1) fun n => (h n).2,
    fun n => OK.limLt f n hf (fun n => (h n).1) fun n => (h n).2⟩
  trans _ _ _ := ltO_trans

#print axioms PaperA8.isNotationSystem_O

/-- … and it is contained in every such system: it is the smallest one. -/
theorem O_least {A : Set ℕ} {r : ℕ → ℕ → Prop} (h : IsNotationSystem A r) :
    KleeneO ⊆ A ∧ ∀ b a, ltO b a → r b a := by
  have key : ∀ o x, OK o x → (o = none → x ∈ A) ∧ ∀ b, o = some b → r b x := by
    intro o x hx
    induction hx with
    | one => exact ⟨fun _ => h.one, fun _ h => nomatch h⟩
    | succ _ ih => exact ⟨fun _ => (h.succ _ (ih.1 rfl)).1, fun _ h => nomatch h⟩
    | succLt _ ih => exact ⟨fun h => (nomatch h), fun b hb => by
        cases hb; exact (h.succ _ (ih.1 rfl)).2⟩
    | succLtTrans _ _ ih1 ih2 => exact ⟨fun h => (nomatch h), fun b hb => by
        cases hb; exact h.trans _ _ _ (ih2.2 _ rfl) (h.succ _ (ih1.1 rfl)).2⟩
    | lim f hf _ _ ih1 ih2 => exact ⟨fun _ => (h.lim _ f hf fun n =>
        ⟨(ih1 n).1 rfl, (ih2 n).2 _ rfl⟩).1, fun _ h => nomatch h⟩
    | limLt f n hf _ _ ih1 ih2 => exact ⟨fun h => (nomatch h), fun b hb => by
        cases hb
        exact (h.lim _ f hf fun n => ⟨(ih1 n).1 rfl, (ih2 n).2 _ rfl⟩).2 n⟩
    | limLtTrans f n hf _ _ _ ih1 ih2 ih3 => exact ⟨fun h => (nomatch h), fun b hb => by
        cases hb
        exact h.trans _ _ _ (ih3.2 _ rfl)
          ((h.lim _ f hf fun n => ⟨(ih1 n).1 rfl, (ih2 n).2 _ rfl⟩).2 n)⟩
  exact ⟨fun x hx => (key _ _ hx).1 rfl, fun b a hb => (key _ _ hb).2 b rfl⟩

#print axioms PaperA8.O_least

/-! ## Jump: “the set of programs that halt given x” -/

/-- “The set of programs that halt given x” (Appendix A.8): the program e reads longer and longer
initial segments of x, and halts on one of them. -/
def HaltSet (X : ℕ → ℕ) : Set ℕ :=
  {e | ∃ L, ((Denumerable.ofNat Code e).eval (Encodable.encode (prefN X L))).Dom}

/-- The jump of the repository, membership without a step bound. -/
theorem mem_jumpSet (X : ℕ → ℕ) (c : Code) (y : ℕ) : Nat.pair (Encodable.encode c) y ∈ JumpSet X ↔
    ∃ L, 1 ∈ c.eval (Nat.pair y (Encodable.encode (prefN X L))) := by
  simp only [JumpSet, Set.mem_ofPred_eq, Nat.unpair_pair, Denumerable.ofNat_encode]
  constructor
  · rintro ⟨L, s, hs⟩; exact ⟨L, Code.evaln_sound (Option.mem_def.2 hs)⟩
  · rintro ⟨L, hL⟩
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hL
    exact ⟨L, s, Option.mem_def.1 hs⟩

#print axioms PaperA8.mem_jumpSet

/-- Jump: the set of programs that halt given X and the repository's `JumpSet X` (pairs of a
program and an input with the output 1) are many-one equivalent, uniformly in X. -/
theorem jump_equiv (X : ℕ → ℕ) : ManyOneEquiv (· ∈ HaltSet X) (· ∈ JumpSet X) := by
  constructor
  · have hp : Partrec fun z : ℕ => ((Denumerable.ofNat Code z.unpair.1).eval z.unpair.2).map
        fun _ => 1 :=
      (Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
        (Computable.snd.comp Computable.unpair)).map (Computable.const 1).to₂
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hp)
    refine ⟨fun e => Nat.pair (Encodable.encode c) e,
      (Primrec₂.natPair.comp (Primrec.const _) Primrec.id).to_comp, fun e => ?_⟩
    show e ∈ HaltSet X ↔ Nat.pair (Encodable.encode c) e ∈ JumpSet X
    rw [mem_jumpSet, hc]
    refine exists_congr fun L => ?_
    simp [Part.mem_map_iff, Part.dom_iff_mem]
  · have hp : Partrec fun z : ℕ => (Part.assert (HighOracle.jumpB z.unpair.1
        (Denumerable.ofNat (List ℕ) z.unpair.2) = true) fun _ => Part.some 0 : Part ℕ) := by
      have h1 : Computable fun z : ℕ => HighOracle.jumpB z.unpair.1
          (Denumerable.ofNat (List ℕ) z.unpair.2) :=
        (HighOracle.primrec_jumpB.comp (Primrec.fst.comp Primrec.unpair)
          ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))).to_comp
      refine (Partrec.cond h1 (Computable.const 0).partrec Partrec.none).of_eq fun z => ?_
      cases h : HighOracle.jumpB z.unpair.1 (Denumerable.ofNat (List ℕ) z.unpair.2)
      · exact (Part.assert_neg (by simp)).symm
      · rw [Part.assert_pos rfl]; rfl
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hp)
    refine ⟨fun i => Encodable.encode (Code.curry c i),
      (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp,
      fun i => ?_⟩
    show i ∈ JumpSet X ↔ Encodable.encode (Code.curry c i) ∈ HaltSet X
    rw [HighOracle.jumpB_iff]
    refine exists_congr fun L => ?_
    simp [Code.eval_curry, hc, Part.assert]

#print axioms PaperA8.jump_equiv

/-- “∅′ is the halting problem”: the jump of the zero sequence is many-one equivalent to the set of
programs that halt on the input 0. -/
theorem jump_zero_equiv : ManyOneEquiv (· ∈ JumpSet fun _ => 0)
    fun e : ℕ => ((Denumerable.ofNat Code e).eval 0).Dom := by
  have hpre : ∀ L, prefN (fun _ => 0) L = (List.range L).map fun _ => 0 := fun L => by
    simp [prefN, List.ofFn_const]
  constructor
  · have hg : Computable₂ fun (z t : ℕ) => HighOracle.jumpB z.unpair.1 ((List.range t).map fun _ => 0) :=
      (HighOracle.primrec_jumpB.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.const 0).to₂)).to_comp
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Partrec.rfind hg.partrec₂))
    refine ⟨fun i => Encodable.encode (Code.curry c i),
      (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp,
      fun i => ?_⟩
    show i ∈ JumpSet (fun _ => 0) ↔
      ((Denumerable.ofNat Code (Encodable.encode (Code.curry c i))).eval 0).Dom
    rw [HighOracle.jumpB_iff, Denumerable.ofNat_encode, Code.eval_curry, hc]
    simp only [hpre, Nat.unpair_pair]
    refine ⟨fun ⟨t, ht⟩ => Nat.rfind_dom.2 ⟨t, ht ▸ Part.mem_some _, fun _ => trivial⟩, fun h => ?_⟩
    obtain ⟨t, ht, -⟩ := Nat.rfind_dom.1 h
    exact ⟨t, (Part.mem_some_iff.1 ht).symm⟩
  · have hp : Partrec fun z : ℕ => ((Denumerable.ofNat Code z.unpair.1).eval 0).map fun _ => 1 :=
      (Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
        (Computable.const 0)).map (Computable.const 1).to₂
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hp)
    refine ⟨fun e => Nat.pair (Encodable.encode c) e,
      (Primrec₂.natPair.comp (Primrec.const _) Primrec.id).to_comp, fun e => ?_⟩
    show ((Denumerable.ofNat Code e).eval 0).Dom ↔
      Nat.pair (Encodable.encode c) e ∈ JumpSet fun _ => 0
    rw [mem_jumpSet, hc]
    simp [Part.mem_map_iff, Part.dom_iff_mem]

#print axioms PaperA8.jump_zero_equiv

/-! ## Indices of programs: the field of the ordering

A.8 says: “The field of the ordering consists of the numbers a with a ≤ a.” It does not say what
happens if a ≤ b holds although a or b is not in the field. The repository then does not call the
relation an ordering. In the other reading only the restriction to the field counts. Corollary 15
holds in both readings. -/

/-- W in the reading in which only the restriction of the relation to its field counts. -/
def WField : Set ℕ :=
  {e | (∀ x, ∃ v, v ≤ 1 ∧ v ∈ (Denumerable.ofNat Code e).eval x) ∧
    IsWellOrdering fun a b => relOf e a a ∧ relOf e b b ∧ relOf e a b}

/-- The repository's W consists of the indices in `WField` whose relation holds only within its
field. -/
theorem mem_W_iff (e : ℕ) : e ∈ W ↔ e ∈ WField ∧ ∀ a b, relOf e a b → relOf e a a ∧ relOf e b b := by
  have key : (∀ a b, relOf e a b → relOf e a a ∧ relOf e b b) →
      (fun a b => relOf e a a ∧ relOf e b b ∧ relOf e a b) = relOf e := fun h => by
    funext a b
    exact propext ⟨fun h => h.2.2, fun hab => ⟨(h a b hab).1, (h a b hab).2, hab⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [key h2.1]; exact h2⟩, h2.1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by rwa [key h3] at h2⟩

#print axioms PaperA8.mem_W_iff

/-- The two readings differ: there is a program in `WField` that is not in W. -/
theorem W_ne_WField : ∃ e, e ∈ WField ∧ e ∉ W := by
  -- the relation {(0, 1)}: its field is empty
  have hF : Computable fun x : ℕ => if x = Nat.pair 0 1 then 1 else 0 :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const 1)
      (Primrec.const 0)).to_comp
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF.partrec)
  have hev : ∀ x, (Denumerable.ofNat Code (Encodable.encode c)).eval x =
      Part.some (if x = Nat.pair 0 1 then 1 else 0) := fun x => by
    rw [Denumerable.ofNat_encode, hc]; rfl
  have hrel : ∀ a b, relOf (Encodable.encode c) a b ↔ a = 0 ∧ b = 1 := fun a b => by
    rw [relOf, hev, Part.mem_some_iff, ← Nat.pair_eq_pair]
    split_ifs with h <;> simp [h]
  refine ⟨Encodable.encode c, ⟨fun x => ⟨_, ?_, by rw [hev]; exact Part.mem_some _⟩, ?_⟩, fun h => ?_⟩
  · split_ifs <;> simp
  · have h0 : (fun a b => relOf (Encodable.encode c) a a ∧ relOf (Encodable.encode c) b b ∧
        relOf (Encodable.encode c) a b) = fun _ _ => False := by
      funext a b; simp only [hrel, eq_iff_iff, iff_false]; omega
    rw [h0]
    exact ⟨by simp, by simp, by simp, fun a b h => h.elim,
      ⟨fun a => ⟨a, fun _ h => h.1.elim⟩⟩⟩
  · have := (h.2.1 0 1 ((hrel 0 1).2 ⟨rfl, rfl⟩)).1
    simp [hrel] at this

#print axioms PaperA8.W_ne_WField

/-- Corollary 15 in the second reading: `WField` is not Σ¹₁ … -/
theorem not_sigma11_WField : ¬ Sigma11 WField := by
  intro h
  apply not_sigma11_W
  have e2 : Computable fun q : (ℕ × ℕ) × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have a2 : Computable fun q : (ℕ × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have b2 : Computable fun q : (ℕ × ℕ) × ℕ => q.2 := Computable.snd
  have A1 : Dl fun (q : (ℕ × ℕ) × ℕ) (_ : ℕ → ℕ) => relOf q.1.1 q.1.2 q.2 →
      relOf q.1.1 q.1.2 q.1.2 ∧ relOf q.1.1 q.2 q.2 :=
    (dl_rel e2 a2 b2).imp ((dl_rel e2 a2 a2).and (dl_rel e2 b2 b2))
  have A : Dl fun (e : ℕ) (_ : ℕ → ℕ) => ∀ a b, relOf e a b → relOf e a a ∧ relOf e b b :=
    (Dl.forall (Dl.forall A1)).of_iff fun _ _ => Iff.rfl
  refine (Normal.sigma11_iff_S11 W).2 ((((Normal.sigma11_iff_S11 WField).1 h).and A.1).of_iff ?_)
  exact fun e _ => (mem_W_iff e).symm

#print axioms PaperA8.not_sigma11_WField

open Classical in
/-- … so the ability to recognize its elements is not hyperarithmetical, and it has no certifiable
version. -/
theorem cor15_WField : (¬ Hyperarithmetic fun n => if n ∈ WField then 1 else 0) ∧
    ¬ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat (fun n => if n ∈ WField then 1 else 0) Φ H ∧
        (Sigma11Cl H ∨ EffSurelyRefutableN H ∨ EffLimitVerifiableN H) := by
  have hn : ¬ Hyperarithmetic fun n => if n ∈ WField then 1 else 0 := by
    intro h
    apply not_sigma11_WField
    have := sigma11_preimage (fun n : ℕ => (n, 1))
      (Computable.pair Computable.id (Computable.const 1)) h.1
    convert this using 1
    ext n
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    split_ifs with hn <;> simp [hn]
  refine ⟨hn, ?_⟩
  rintro ⟨Φ, H, hF, hH | hH⟩
  · exact thm14b hn ⟨Φ, H, hF, hH⟩
  · exact thm14b_special hn ⟨Φ, H, hF, hH⟩

#print axioms PaperA8.cor15_WField

/-! ## The paragraph after Theorem 17 -/

/-- The three items of the paragraph, in the words of the paper, for the answers 0 and 1 in the
first two (the set A of Theorem 17) and for natural numbers in the third. -/
theorem after_thm17 :
    (∀ (q : List (ℕ × Bool) → ℕ) (M : List (ℕ × Bool) → Bool) (H : Set (List ℕ → Bool)),
      (∀ σ, σ ∈ H ↔ ∃ n, M (runM q σ n) = true) → H.Nonempty → ∃ σ ∈ H, Computable σ) ∧
    (∀ (q : List (ℕ × Bool) → ℕ) (M : List (ℕ × Bool) → Bool) (H : Set (List ℕ → Bool)),
      Computable q → Computable M → H.Nonempty → (∀ σ ∈ H, ¬ Computable σ) →
      ((∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (runM q σ t) = true) ∨
        ∀ σ, σ ∉ H ↔ ∃ n, M (runM q σ n) = true) →
      Cardinal.mk (answers q '' H) = Cardinal.continuum) ∧
    ∀ f : ℕ → ℕ,
      (Hyperarithmetic f ↔ ∃ (q : List (ℕ × ℕ) → ℕ) (M : List (ℕ × ℕ) → Bool)
        (Φ : List ℕ → ℕ → Option ℕ) (H : Set (List ℕ → ℕ)), Computable q ∧ Computable M ∧
          Computable₂ Φ ∧ H.Nonempty ∧ (∀ σ, σ ∉ H ↔ ∃ n, M (runM q σ n) = true) ∧
            ∀ σ ∈ H, ∀ n, Outputs Φ (answers q σ) n (f n)) ∧
      (Hyperarithmetic f ↔ ∃ (q : List (ℕ × ℕ) → ℕ) (M : List (ℕ × ℕ) → Bool)
        (Φ : List ℕ → ℕ → Option ℕ) (H : Set (List ℕ → ℕ)), Computable q ∧ Computable M ∧
          Computable₂ Φ ∧ H.Nonempty ∧ (∀ σ, σ ∈ H ↔ ∃ s, ∀ t ≥ s, M (runM q σ t) = true) ∧
            ∀ σ ∈ H, ∀ n, Outputs Φ (answers q σ) n (f n)) :=
  ⟨fun q M H hH hne => memory_thm1a q M H hH hne,
    fun _ _ _ hq hM hne hK h => h.elim (fun h => memory_thm9_limit hq hM h hne hK)
      fun h => memory_thm9_refutable hq hM h hne hK,
    fun _ => ⟨memory_thm14_iff, memory_thm14_iff_limit⟩⟩

#print axioms PaperA8.after_thm17

/-- The first item holds for every answer set with computable elements to choose from, for example
for natural numbers. -/
theorem after_thm17_first {α : Type} [Primcodable α] [Inhabited α] (q : List (ℕ × α) → ℕ)
    (M : List (ℕ × α) → Bool) (H : Set (List ℕ → α))
    (hH : ∀ σ, σ ∈ H ↔ ∃ n, M (runM q σ n) = true) (hne : H.Nonempty) :
    ∃ σ ∈ H, Computable σ := by
  obtain ⟨A, ⟨M', hM'⟩, rfl⟩ := (memory_surely_iff q H).1 ⟨M, hH⟩
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨n, hn⟩ := (hM' _).1 hσ
  let a : ℕ → α := fun i => (prefN (answers q σ) n).getD i default
  have ha : prefN a n = prefN (answers q σ) n := by
    refine List.ext_getElem (by simp [prefN]) fun i h1 h2 => ?_
    simp [a, prefN]
  refine ⟨recite a, ?_, computable_recite ((Primrec.list_getD default).comp (Primrec.const _)
    Primrec.id).to_comp⟩
  rw [mem_preimage, answers_recite]
  exact (hM' a).2 ⟨n, by rwa [ha]⟩

#print axioms PaperA8.after_thm17_first

/-- The second item needs the answers 0 and 1: with infinitely many possible answers it is false.
The judge that asks 0, 1, 2, … refutes the single answer sequence y* of Proposition 13 with
certainty, no respondent with these answers is computable, and there is one answer sequence. This is
Proposition 18(e) for respondents with memory. -/
theorem after_thm17_second_fails : ∃ (q : List (ℕ × (Bool × ℕ)) → ℕ)
    (M : List (ℕ × (Bool × ℕ)) → Bool) (H : Set (List ℕ → Bool × ℕ)),
    Computable q ∧ Computable M ∧ H.Nonempty ∧ (∀ σ ∈ H, ¬ Computable σ) ∧
      (∀ σ, σ ∉ H ↔ ∃ n, M (runM q σ n) = true) ∧ Cardinal.mk (answers q '' H) = 1 := by
  obtain ⟨M, hM, hy⟩ := prop13_refutable
  have hy' : ∀ a, a ≠ yNStar ↔ ∃ n, M (prefN a n) = true := fun a => by
    rw [← hy, prop13_singleton]; rfl
  refine ⟨List.length, fun t => M (t.map Prod.snd), answers List.length ⁻¹' {yNStar},
    Computable.list_length, hM.comp computable_map_snd, ⟨recite yNStar, answers_recite _ _⟩,
    fun σ hσ hc => ?_, fun σ => ?_, ?_⟩
  · refine prop13_excludes yNStar yNStar_mem ?_
    have hl : ∀ n, (runM List.length σ n).map Prod.fst = List.range n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [runM, List.map_append, ih, List.range_succ]; simp [length_runM]
    have h1 : answers List.length σ = fun n => σ (List.range (n + 1)) := by
      funext n
      simp only [answers, hl, length_runM, List.range_succ]
    rw [mem_preimage, mem_singleton_iff, h1] at hσ
    rw [← hσ]
    exact hc.comp (Primrec.list_range.comp Primrec.succ).to_comp
  · simp only [map_snd_runM]; exact hy' _
  · rw [image_preimage_eq _ fun a => ⟨recite a, answers_recite _ a⟩, Cardinal.mk_singleton]

#print axioms PaperA8.after_thm17_second_fails

end PaperA8
