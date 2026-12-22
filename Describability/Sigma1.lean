import Describability.Arith

/-!
# Bounded (Δ₀) formulas and Σ₁-representability

Lemma 11 needs a "Σ₁-shaped" description of halting: ∃W δ(W, e), where δ is a bounded (Δ₀)
formula. To this end we rebuild representability so that for every primitive recursive F there is
a Δ₀ formula δ(w, z, x⃗) that is monotone in w and satisfies z = F(x⃗) ⇔ ∃w δ(w, z, x⃗).
-/

namespace Describability

open Formula

/-! ## Δ₀ formulas -/

/-- The term does not contain the variable with index 0. -/
def Term.Fresh0 : Term → Prop
  | .zero => True
  | .succ t => t.Fresh0
  | .add a b => a.Fresh0 ∧ b.Fresh0
  | .mul a b => a.Fresh0 ∧ b.Fresh0
  | .var i => i ≠ 0

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem Term.eval_fresh0 {t : Term} (h : t.Fresh0) (a b : ℕ) (ρ : ℕ → ℕ) :
    t.eval (scons a ρ) = t.eval (scons b ρ) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [eval, ih h]
  | add x y ihx ihy => simp [eval, ihx h.1, ihy h.2]
  | mul x y ihx ihy => simp [eval, ihx h.1, ihy h.2]
  | var i => cases i with
    | zero => exact absurd rfl h
    | succ i => rfl

#print axioms Describability.Term.eval_fresh0

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem Term.fresh0_rename_lift (f : ℕ → ℕ) {t : Term} (h : t.Fresh0) :
    (t.rename (liftRen f)).Fresh0 := by
  induction t with
  | zero => trivial
  | succ t ih => exact ih h
  | add x y ihx ihy => exact ⟨ihx h.1, ihy h.2⟩
  | mul x y ihx ihy => exact ⟨ihx h.1, ihy h.2⟩
  | var i => cases i with
    | zero => exact absurd rfl h
    | succ i => simp [rename, liftRen, Fresh0]

#print axioms Describability.Term.fresh0_rename_lift

/-- Bounded (Δ₀) formula: atoms, ¬, ∧ and the bounded quantifier ∃x (x < t ∧ φ), where the bound
t does not contain x. -/
inductive IsD0 : Formula → Prop
  | eq (a b : Term) : IsD0 (.eq a b)
  | lt (a b : Term) : IsD0 (.lt a b)
  | neg {φ : Formula} : IsD0 φ → IsD0 (.neg φ)
  | and {φ ψ : Formula} : IsD0 φ → IsD0 ψ → IsD0 (.and φ ψ)
  | bex {t : Term} {φ : Formula} : t.Fresh0 → IsD0 φ → IsD0 (.ex (.and (.lt (.var 0) t) φ))

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem IsD0.rename {φ : Formula} (h : IsD0 φ) (f : ℕ → ℕ) : IsD0 (φ.rename f) := by
  induction h generalizing f with
  | eq a b => exact .eq _ _
  | lt a b => exact .lt _ _
  | neg _ ih => exact .neg (ih f)
  | and _ _ ihφ ihψ => exact .and (ihφ f) (ihψ f)
  | bex ht _ ih => exact .bex (Term.fresh0_rename_lift f ht) (ih (liftRen f))

#print axioms Describability.IsD0.rename

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem IsD0.andList {l : List Formula} (h : ∀ φ ∈ l, IsD0 φ) : IsD0 (andList l) := by
  induction l with
  | nil => exact .eq _ _
  | cons φ l ih => exact .and (h φ (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

#print axioms Describability.IsD0.andList

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem IsD0.or {φ ψ : Formula} (h1 : IsD0 φ) (h2 : IsD0 ψ) : IsD0 (Formula.or φ ψ) :=
  .neg (.and (.neg h1) (.neg h2))

#print axioms Describability.IsD0.or

/-- The semantics of the bounded quantifier. -/
theorem sat_bex {t : Term} (ht : t.Fresh0) (φ : Formula) (ρ : ℕ → ℕ) :
    Sat ρ (.ex (.and (.lt (.var 0) t) φ)) ↔ ∃ a < t.eval (scons 0 ρ), Sat (scons a ρ) φ := by
  simp only [sat_ex, sat_and, sat_lt, Term.eval, scons]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, by rwa [Term.eval_fresh0 ht a 0] at ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, by rwa [Term.eval_fresh0 ht a 0], h⟩

#print axioms Describability.sat_bex

/-! ## The Δ₀ definition of the β function -/

/-- out = β(s, i) in bounded form; variables: 0 = out, 1 = s, 2 = i. -/
def betaD : Formula :=
  -- a < s + 1; afterwards: 0 = a, 1 = out, 2 = s, 3 = i
  .ex (.and (.lt (.var 0) (.succ (.var 2)))
  -- b < s + 1; afterwards: 0 = b, 1 = a, 2 = out, 3 = s, 4 = i
  (.ex (.and (.lt (.var 0) (.succ (.var 3)))
    (.and (pairF.rename (ren3 3 1 0))
      (.and (.lt (.var 2) (.add (.mul (.succ (.var 4)) (.var 0)) (.succ .zero)))
        -- q < a + 1; afterwards: 0 = q, 1 = b, 2 = a, 3 = out, 4 = s, 5 = i
        (.ex (.and (.lt (.var 0) (.succ (.var 2)))
          (.eq (.var 2) (.add (.mul (.var 0) (.add (.mul (.succ (.var 5)) (.var 1))
            (.succ .zero))) (.var 3))))))))))

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem isD0_pairF : IsD0 pairF := by
  unfold pairF
  exact .or (.and (.lt _ _) (.eq _ _)) (.and (.neg (.lt _ _)) (.eq _ _))

#print axioms Describability.isD0_pairF

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem isD0_betaD : IsD0 betaD := by
  unfold betaD
  refine .bex (by simp [Term.Fresh0]) (.bex (by simp [Term.Fresh0]) (.and (isD0_pairF.rename _)
    (.and (.lt _ _) (.bex (by simp [Term.Fresh0]) (.eq _ _)))))

#print axioms Describability.isD0_betaD

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem closedBelow_betaD : betaD.ClosedBelow 3 := by decide

#print axioms Describability.closedBelow_betaD

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem sat_betaD (ρ : ℕ → ℕ) : Sat ρ betaD ↔ ρ 0 = Nat.beta (ρ 1) (ρ 2) := by
  rw [← sat_betaF]
  simp only [betaD, betaF, sat_ex, sat_and, sat_lt, sat_eq, Term.eval, scons]
  constructor
  · rintro ⟨a, -, b, -, hp, hlt, q, -, hq⟩
    exact ⟨a, b, hp, hlt, q, hq⟩
  · rintro ⟨a, b, hp, hlt, q, hq⟩
    have hp' := hp
    simp only [sat_rename, sat_pairF, Function.comp, scons, ↓reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hp'
    refine ⟨a, ?_, b, ?_, hp, hlt, q, ?_, hq⟩
    · have := Nat.left_le_pair a b; omega
    · have := Nat.right_le_pair a b; omega
    · have : q ≤ q * ((ρ 2 + 1) * b + (0 + 1)) := Nat.le_mul_of_pos_right q (by omega)
      omega

#print axioms Describability.sat_betaD

/-! ## Bounded quantifier block -/

/-- k bounded ∃ in a row; for each of them the bound is the variable with index d of the outer
context. -/
def bexW : ℕ → ℕ → Formula → Formula
  | _, 0, φ => φ
  | d, k + 1, φ => .ex (.and (.lt (.var 0) (.var (d + 1))) (bexW (d + 1) k φ))

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem sat_bexW (d k : ℕ) (φ : Formula) (σ : ℕ → ℕ) :
    Sat σ (bexW d k φ) ↔ ∃ w : Fin k → ℕ, (∀ i, w i < σ d) ∧ Sat (prep k w σ) φ := by
  induction k generalizing d σ with
  | zero =>
    have hp : ∀ w : Fin 0 → ℕ, prep 0 w σ = σ := fun w => funext fun i => by simp [prep]
    simp only [bexW, hp]
    exact ⟨fun h => ⟨Fin.elim0, fun i => i.elim0, h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ k ih =>
    simp only [bexW, sat_ex, sat_and, sat_lt, Term.eval, scons, ih, prep_scons]
    constructor
    · rintro ⟨a, ha, w, hw, h⟩
      refine ⟨Fin.snoc w a, fun i => ?_, h⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hw j
    · rintro ⟨w, hw, h⟩
      refine ⟨w (Fin.last k), hw _, Fin.init w, fun i => hw _, ?_⟩
      rwa [Fin.snoc_init_self]

#print axioms Describability.sat_bexW

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem IsD0.bexW {φ : Formula} (h : IsD0 φ) (d k : ℕ) : IsD0 (bexW d k φ) := by
  induction k generalizing d with
  | zero => exact h
  | succ k ih => exact .bex (by simp [Term.Fresh0]) (ih (d + 1))

#print axioms Describability.IsD0.bexW

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem closedBelow_bexW {φ : Formula} {d k n : ℕ} (h : φ.ClosedBelow (n + k)) (hd : d < n) :
    (bexW d k φ).ClosedBelow n := by
  induction k generalizing d n with
  | zero => simpa [bexW] using h
  | succ k ih =>
    refine ⟨⟨by simp [Term.ClosedBelow], by simp [Term.ClosedBelow]; omega⟩,
      ih (n := n + 1) (by rwa [show n + 1 + k = n + (k + 1) by omega]) (by omega)⟩

#print axioms Describability.closedBelow_bexW

/-! ## Σ₁-representability -/

/-- The formula δ is monotone in its variable with index 0 (the bound). -/
def MonoW (δ : Formula) : Prop :=
  ∀ ρ w w', w ≤ w' → Sat (scons w ρ) δ → Sat (scons w' ρ) δ

/-- F is Σ₁-representable: there is a Δ₀ formula δ(w, z, x₁, …, xₙ) that is monotone in w and
satisfies z = F(x⃗) ⇔ ∃w δ(w, z, x⃗). -/
def ReprS (n : ℕ) (F : List.Vector ℕ n → ℕ) : Prop :=
  ∃ δ : Formula, IsD0 δ ∧ δ.ClosedBelow (n + 2) ∧ MonoW δ ∧
    ∀ ρ, ρ 0 = F (envV ρ n) ↔ ∃ w, Sat (scons w ρ) δ

/-- A formula independent of w is monotone. -/
theorem monoW_of_indep {δ : Formula} (h : ∀ ρ w w', Sat (scons w ρ) δ → Sat (scons w' ρ) δ) :
    MonoW δ := fun ρ w w' _ hs => h ρ w w' hs

#print axioms Describability.monoW_of_indep

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem reprS_zero : ReprS 0 fun _ => 0 :=
  ⟨.eq (.var 1) .zero, .eq _ _, by decide,
    monoW_of_indep fun ρ w w' h => by simpa [Term.eval, scons] using h,
    fun ρ => by simp [Term.eval, scons]⟩

#print axioms Describability.reprS_zero

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem reprS_succ : ReprS 1 fun v => v.head + 1 :=
  ⟨.eq (.var 1) (.succ (.var 2)), .eq _ _, by decide,
    monoW_of_indep fun ρ w w' h => by simpa [Term.eval, scons] using h,
    fun ρ => by simp [Term.eval, scons, envV]⟩

#print axioms Describability.reprS_succ

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem reprS_get {n : ℕ} (i : Fin n) : ReprS n fun v => v.get i :=
  ⟨.eq (.var 1) (.var (i + 2)), .eq _ _, by simp [ClosedBelow, Term.ClosedBelow],
    monoW_of_indep fun ρ w w' h => by simpa [Term.eval, scons] using h,
    fun ρ => by simp [Term.eval, scons, envV]⟩

#print axioms Describability.reprS_get

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem reprS_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : ReprS n f) (hg : ∀ i, ReprS m (g i)) :
    ReprS m fun a => f (List.Vector.ofFn fun i => g i a) := by
  obtain ⟨δf, hdf, hcf, hmf, hsf⟩ := hf
  choose δg hdg hcg hmg hsg using hg
  let rG : Fin n → ℕ → ℕ := fun i j => if j = 0 then n else if j = 1 then i else n + j
  let rF : ℕ → ℕ := fun j => if j = 0 then n else if j = 1 then n + 1 else
    if j - 2 < n then j - 2 else n + 1
  let ψ : Formula := .and (andList (List.ofFn fun i => (δg i).rename (rG i))) (δf.rename rF)
  -- the exact form of the environments
  have E1 : ∀ (W : ℕ) (ρ : ℕ → ℕ) (w : Fin n → ℕ) (i : Fin n),
      prep n w (scons W ρ) ∘ rG i = scons W (scons (w i) (fun k => ρ (k + 1))) := by
    intro W ρ w i
    funext j
    rcases j with _ | _ | j
    · simp [rG, prep, scons]
    · simp [rG, prep, scons]
    · simp only [Function.comp, rG, prep]
      simp [show ¬ n + (j + 2) < n by omega, show n + (j + 2) - n = j + 2 by omega, scons]
  let Pw : ℕ → (Fin n → ℕ) → ℕ → ℕ := fun z w k => if h : k < n then w ⟨k, h⟩ else z
  have E2 : ∀ (W : ℕ) (ρ : ℕ → ℕ) (w : Fin n → ℕ),
      prep n w (scons W ρ) ∘ rF = scons W (scons (ρ 0) (Pw (ρ 0) w)) := by
    intro W ρ w
    funext j
    rcases j with _ | _ | j
    · simp [rF, prep, scons]
    · simp [rF, prep, scons]
    · simp only [Function.comp, rF, Pw, scons]
      by_cases hj : j < n
      · simp [hj, prep]
      · simp [hj, prep, scons]
  have hPw : ∀ z (w : Fin n → ℕ), envV (scons z (Pw z w)) n = List.Vector.ofFn w := by
    intro z w
    apply List.Vector.ext
    intro k
    simp [envV, scons, Pw]
  have hρx : ∀ (ρ : ℕ → ℕ) (a : ℕ), envV (scons a (fun k => ρ (k + 1))) m = envV ρ m :=
    fun ρ a => envV_ext fun k => by simp [scons]
  have hsat : ∀ W ρ, Sat (scons W ρ) (bexW 0 n ψ) ↔ ∃ w : Fin n → ℕ, (∀ i, w i < W) ∧
      (∀ i, Sat (scons W (scons (w i) (fun k => ρ (k + 1)))) (δg i)) ∧
      Sat (scons W (scons (ρ 0) (Pw (ρ 0) w))) δf := by
    intro W ρ
    simp only [sat_bexW, ψ, sat_and, sat_andList, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, sat_rename, E1, E2]
    rfl
  refine ⟨bexW 0 n ψ, (IsD0.and (IsD0.andList fun φ hφ => ?_) (hdf.rename _)).bexW 0 n,
    closedBelow_bexW ⟨closedBelow_andList fun φ hφ => ?_, ?_⟩ (by omega), ?_, fun ρ => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
    exact (hdg i).rename _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
    refine closedBelow_rename (hcg i) fun j hj => ?_
    simp only [rG]; split_ifs <;> omega
  · refine closedBelow_rename hcf fun j hj => ?_
    simp only [rF]; split_ifs <;> omega
  · -- monotonicity
    intro ρ W W' hW h
    rw [hsat] at h ⊢
    obtain ⟨w, hw, hgi, hfi⟩ := h
    exact ⟨w, fun i => lt_of_lt_of_le (hw i) hW, fun i => hmg i _ _ _ hW (hgi i),
      hmf _ _ _ hW hfi⟩
  · -- semantics
    simp only [hsat]
    constructor
    · intro hz
      let y : Fin n → ℕ := fun i => g i (envV ρ m)
      have hwi : ∀ i, ∃ wi, Sat (scons wi (scons (y i) (fun k => ρ (k + 1)))) (δg i) := by
        intro i
        exact (hsg i _).1 (by simp [hρx, y, scons])
      choose wi hwi using hwi
      obtain ⟨wf, hwf⟩ := (hsf (scons (ρ 0) (Pw (ρ 0) y))).1 (by simpa [hPw, scons] using hz)
      let W := wf + ∑ i, (wi i + y i + 1)
      have hle : ∀ i, wi i + y i + 1 ≤ ∑ i, (wi i + y i + 1) := fun i =>
        Finset.single_le_sum (f := fun i => wi i + y i + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      refine ⟨W, y, fun i => by have := hle i; omega,
        fun i => hmg i _ _ _ (by have := hle i; omega) (hwi i),
        hmf _ _ _ (by omega) hwf⟩
    · rintro ⟨W, w, -, hgi, hfi⟩
      have hw : ∀ i, w i = g i (envV ρ m) := fun i => by
        have := (hsg i _).2 ⟨W, hgi i⟩
        simpa [hρx, scons] using this
      have := (hsf _).2 ⟨W, hfi⟩
      simp only [hPw, scons] at this
      rw [this]
      congr 1
      apply List.Vector.ext
      intro k
      simp [hw k]

#print axioms Describability.reprS_comp

-- Auxiliary lemma for Lemma 11 (Σ₁-representability); no separate counterpart in the paper (formalization tool).
theorem reprS_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : ReprS n f) (hg : ReprS (n + 2) g) :
    ReprS (n + 1) fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  obtain ⟨δf, hdf, hcf, hmf, hsf⟩ := hf
  obtain ⟨δg, hdg, hcg, hmg, hsg⟩ := hg
  let rfA : ℕ → ℕ := fun j => if j = 0 then 3 else if j = 1 then 1 else j + 4
  let rgQ : ℕ → ℕ := fun j => if j = 0 then 5 else if j = 1 then 1 else if j = 2 then 3 else
    if j = 3 then 2 else j + 4
  -- A: ∃u<W ∃i₀<1 (i₀ = 0 ∧ u = β(s, i₀) ∧ δf(W, u, x));
  -- variables: 0 = i₀, 1 = u, 2 = s, 3 = W, 6 + j = x_j
  let A : Formula := .ex (.and (.lt (.var 0) (.var 2)) (.ex (.and (.lt (.var 0) (.succ .zero))
    (.and (.eq (.var 0) .zero) (.and (betaD.rename (ren3 1 2 0)) (δf.rename rfA))))))
  -- Qb: i₁ = i+1 ∧ u = β(s,i) ∧ u' = β(s,i₁) ∧ δg(W, u', i, u, x);
  -- variables: 0 = i₁, 1 = u', 2 = u, 3 = i, 4 = s, 5 = W, 8 + j = x_j
  let Qb : Formula := .and (.eq (.var 0) (.succ (.var 3))) (.and (betaD.rename (ren3 2 4 3))
    (.and (betaD.rename (ren3 1 4 0)) (δg.rename rgQ)))
  let Q : Formula := .ex (.and (.lt (.var 0) (.var 3)) (.ex (.and (.lt (.var 0) (.var 4))
    (.ex (.and (.lt (.var 0) (.succ (.succ (.var 3)))) Qb)))))
  -- B: ∀ i < y Q; variables: 0 = i, 1 = s, 2 = W, 4 = y
  let B : Formula := .neg (.ex (.and (.lt (.var 0) (.var 4)) (.neg Q)))
  -- C: z = β(s, y); variables: 0 = s, 2 = z, 3 = y
  let C : Formula := betaD.rename (ren3 2 0 3)
  let δ : Formula := .ex (.and (.lt (.var 0) (.var 1)) (.and A (.and B C)))
  have EA : ∀ (i₀ u s W : ℕ) (ρ : ℕ → ℕ),
      scons i₀ (scons u (scons s (scons W ρ))) ∘ rfA = scons W (scons u (fun k => ρ (k + 2))) := by
    intro i₀ u s W ρ
    funext j
    rcases j with _ | _ | j <;> simp [rfA, scons]
  have EQ : ∀ (i₁ u' u i s W : ℕ) (ρ : ℕ → ℕ),
      scons i₁ (scons u' (scons u (scons i (scons s (scons W ρ))))) ∘ rgQ =
        scons W (scons u' (scons i (scons u (fun k => ρ (k + 2))))) := by
    intro i₁ u' u i s W ρ
    funext j
    rcases j with _ | _ | _ | _ | j <;> simp [rgQ, scons]
  have hsat : ∀ W ρ, Sat (scons W ρ) δ ↔ ∃ s < W,
      (∃ u < W, u = Nat.beta s 0 ∧ Sat (scons W (scons u (fun k => ρ (k + 2)))) δf) ∧
      (∀ i < ρ 1, ∃ u < W, ∃ u' < W, u = Nat.beta s i ∧ u' = Nat.beta s (i + 1) ∧
        Sat (scons W (scons u' (scons i (scons u (fun k => ρ (k + 2)))))) δg) ∧
      ρ 0 = Nat.beta s (ρ 1) := by
    intro W ρ
    simp only [δ, A, B, C, Q, Qb, sat_ex, sat_and, sat_lt, sat_eq, sat_neg, sat_rename,
      sat_betaD, EA, EQ, Term.eval, Function.comp, ren3, scons, ↓reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    constructor
    · rintro ⟨s, hs, ⟨u, hu, i₀, -, rfl, rfl, hfs⟩, hB, hC⟩
      refine ⟨s, hs, ⟨_, hu, rfl, hfs⟩, fun i hi => ?_, hC⟩
      by_contra hne
      refine hB ⟨i, hi, ?_⟩
      rintro ⟨u, hu, u', hu', i₁, -, rfl, rfl, rfl, hgs⟩
      exact hne ⟨_, hu, _, hu', rfl, rfl, hgs⟩
    · rintro ⟨s, hs, ⟨u, hu, rfl, hfs⟩, hB, hC⟩
      refine ⟨s, hs, ⟨_, hu, 0, by omega, rfl, rfl, hfs⟩, ?_, hC⟩
      rintro ⟨i, hi, hn⟩
      obtain ⟨u, hu, u', hu', rfl, rfl, hgs⟩ := hB i hi
      exact hn ⟨_, hu, _, hu', i + 1, by omega, rfl, rfl, rfl, hgs⟩
  refine ⟨δ, ?_, ?_, ?_, fun ρ => ?_⟩
  · -- Δ₀
    have hF : ∀ k, (Term.var (k + 1)).Fresh0 := fun k => by simp [Term.Fresh0]
    exact .bex (hF 0) (.and (.bex (hF 1) (.bex (by simp [Term.Fresh0])
      (.and (.eq _ _) (.and (isD0_betaD.rename _) (hdf.rename _)))))
      (.and (.neg (.bex (hF 3) (.neg (.bex (hF 2) (.bex (hF 3) (.bex (by simp [Term.Fresh0])
        (.and (.eq _ _) (.and (isD0_betaD.rename _) (.and (isD0_betaD.rename _)
          (hdg.rename _)))))))))) (isD0_betaD.rename _)))
  · -- closedness
    have h3 := closedBelow_betaD
    have hr3 : ∀ {a b c k : ℕ}, a < k → b < k → c < k → ∀ i < 3, ren3 a b c i < k :=
      fun ha hb hc i _ => by simp only [ren3]; split_ifs <;> assumption
    simp only [cb_ex, cb_and, cb_neg, cb_eq, cb_lt, cbT_var, cbT_zero, cbT_succ, δ, A, B, C, Q, Qb]
    repeat' first
      | omega
      | exact True.intro
      | exact closedBelow_rename h3 (hr3 (by omega) (by omega) (by omega))
      | exact closedBelow_rename hcf fun j hj => by simp only [rfA]; split_ifs <;> omega
      | exact closedBelow_rename hcg fun j hj => by simp only [rgQ]; split_ifs <;> omega
      | refine ⟨?_, ?_⟩
  · -- monotonicity
    intro ρ W W' hW h
    rw [hsat] at h ⊢
    obtain ⟨s, hs, ⟨u, hu, hu0, hfs⟩, hB, hC⟩ := h
    refine ⟨s, by omega, ⟨u, by omega, hu0, hmf _ _ _ hW hfs⟩, fun i hi => ?_, hC⟩
    obtain ⟨u, hu, u', hu', h1, h2, hgs⟩ := hB i hi
    exact ⟨u, by omega, u', by omega, h1, h2, hmg _ _ _ hW hgs⟩
  · -- semantics
    set x : List.Vector ℕ n := envV (fun i => ρ (i + 1)) n with hx
    have hv : envV ρ (n + 1) = ρ 1 ::ᵥ x := envV_succ ρ n
    have hxf : ∀ u, envV (scons u (fun k => ρ (k + 2))) n = x := fun u =>
      envV_ext fun k => by simp [scons]
    have hxg : ∀ u' i u, envV (scons u' (scons i (scons u (fun k => ρ (k + 2))))) (n + 2) =
        i ::ᵥ u ::ᵥ x := fun u' i u => by
      rw [envV_succ, envV_succ]
      simp only [scons]
      congr 2
    have hsf' : ∀ u, (u = f x ↔ ∃ w, Sat (scons w (scons u (fun k => ρ (k + 2)))) δf) :=
      fun u => by have := hsf (scons u (fun k => ρ (k + 2))); simpa [hxf, scons] using this
    have hsg' : ∀ u' i u, (u' = g (i ::ᵥ u ::ᵥ x) ↔
        ∃ w, Sat (scons w (scons u' (scons i (scons u (fun k => ρ (k + 2)))))) δg) :=
      fun u' i u => by
        have := hsg (scons u' (scons i (scons u (fun k => ρ (k + 2)))))
        simpa [hxg, scons] using this
    rw [hv]
    simp only [List.Vector.head_cons, List.Vector.tail_cons]
    rw [← beta_rec_iff]
    simp only [hsat]
    constructor
    · rintro ⟨s, h0, hstep, hC⟩
      obtain ⟨wf, hwf⟩ := (hsf' _).1 h0
      have hwg : ∀ i, ∃ w, i < ρ 1 → Sat (scons w (scons (Nat.beta s (i + 1))
          (scons i (scons (Nat.beta s i) (fun k => ρ (k + 2)))))) δg := by
        intro i
        by_cases hi : i < ρ 1
        · obtain ⟨w, hw⟩ := (hsg' _ _ _).1 (hstep i hi)
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose wg hwg using hwg
      let S := ∑ i ∈ Finset.range (ρ 1 + 1), (wg i + Nat.beta s i + 1)
      have hS : ∀ i ≤ ρ 1, wg i + Nat.beta s i + 1 ≤ S := fun i hi =>
        Finset.single_le_sum (f := fun i => wg i + Nat.beta s i + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))
      refine ⟨s + 1 + wf + S, s, by omega, ⟨_, ?_, rfl, hmf _ _ _ (by omega) hwf⟩,
        fun i hi => ⟨_, ?_, _, ?_, rfl, rfl, hmg _ _ _ ?_ (hwg i hi)⟩, hC⟩
      · have := hS 0 (by omega); omega
      · have := hS i (by omega); omega
      · have := hS (i + 1) (by omega); omega
      · have := hS i (by omega); omega
    · rintro ⟨W, s, -, ⟨u, -, rfl, hfs⟩, hB, hC⟩
      refine ⟨s, (hsf' _).2 ⟨W, hfs⟩, fun i hi => ?_, hC⟩
      obtain ⟨u, -, u', -, rfl, rfl, hgs⟩ := hB i hi
      exact (hsg' _ _ _).2 ⟨W, hgs⟩

#print axioms Describability.reprS_prec

/-- Every primitive recursive function is Σ₁-representable (with a Δ₀ matrix). -/
theorem reprS_of_primrec' {n : ℕ} {F : List.Vector ℕ n → ℕ} (hF : Nat.Primrec' F) :
    ReprS n F := by
  induction hF with
  | zero => exact reprS_zero
  | succ => exact reprS_succ
  | get i => exact reprS_get i
  | comp g _ _ hf hg => exact reprS_comp g hf hg
  | prec _ _ hf hg => exact reprS_prec hf hg

#print axioms Describability.reprS_of_primrec'

end Describability
