import Bridge6Machine

/-!
# One loop is enough: every loop with primitive recursive parts is a register program

The state of the loop is a number σ. In each round the program looks at `act σ`: 0 means halt with the result `res σ`,
1 and 2 mean print the bit 0 or 1, everything else means go on. Then it reads one input bit and one value of the oracle,
at places that depend on σ, and computes the next state. The first state is computed from the input n (register 0)
and from a number e that is written into the program (`prog`); this gives the index e ↦ encode (prog fix e).
-/

open Part6

namespace Machine6

/-- A block for a function of one number, from register a to register out. -/
theorem able₁ {f : ℕ → ℕ} (hf : Primrec f) (a out s : ℕ) (ha : a < s) (ho : out < s) :
    ∃ F, Able F ∧ ∀ ρ, F ρ out = f (ρ a) ∧ ∀ r < s, r ≠ out → F ρ r = ρ r := by
  obtain ⟨F, hF, h⟩ := cmp_of_prim (f := fun v : List.Vector ℕ 1 => f (v.get 0))
    (hf.comp (Primrec.vector_get.comp .id (.const 0))) (fun _ => a) out s (fun _ => ha) ho
  exact ⟨F, hF, fun ρ => ⟨by simp only [(h ρ).1, List.Vector.get_ofFn], (h ρ).2⟩⟩

#print axioms Machine6.able₁

/-- A block for a function of two numbers. -/
theorem able₂ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (a b out s : ℕ) (ha : a < s) (hb : b < s) (ho : out < s) :
    ∃ F, Able F ∧ ∀ ρ, F ρ out = f (ρ a) (ρ b) ∧ ∀ r < s, r ≠ out → F ρ r = ρ r := by
  obtain ⟨F, hF, h⟩ := cmp_of_prim (f := fun v : List.Vector ℕ 2 => f (v.get 0) (v.get 1))
    (hf.comp (Primrec.vector_get.comp .id (.const 0)) (Primrec.vector_get.comp .id (.const 1)))
    ![a, b] out s (by simp [Fin.forall_fin_two, ha, hb]) ho
  exact ⟨F, hF, fun ρ => ⟨by simp [(h ρ).1, List.Vector.get_ofFn], (h ρ).2⟩⟩

#print axioms Machine6.able₂

/-- A block for a function of three numbers. -/
theorem able₃ {f : ℕ → ℕ × ℕ → ℕ} (hf : Primrec₂ f) (a b c out s : ℕ) (ha : a < s) (hb : b < s) (hc : c < s)
    (ho : out < s) : ∃ F, Able F ∧ ∀ ρ, F ρ out = f (ρ a) (ρ b, ρ c) ∧ ∀ r < s, r ≠ out → F ρ r = ρ r := by
  obtain ⟨F, hF, h⟩ := cmp_of_prim (f := fun v : List.Vector ℕ 3 => f (v.get 0) (v.get 1, v.get 2))
    (hf.comp (Primrec.vector_get.comp .id (.const 0)) ((Primrec.vector_get.comp .id (.const 1)).pair
      (Primrec.vector_get.comp .id (.const 2))))
    ![a, b, c] out s (by simp [Fin.forall_fin_succ, ha, hb, hc]) ho
  exact ⟨F, hF, fun ρ => ⟨by simp [(h ρ).1, List.Vector.get_ofFn], (h ρ).2⟩⟩

#print axioms Machine6.able₃

/-- The parts of a loop. -/
structure Loop where
  init : ℕ → ℕ → ℕ
  act : ℕ → ℕ
  idx : ℕ → ℕ
  ora : ℕ → ℕ
  step : ℕ → ℕ × ℕ → ℕ
  res : ℕ → ℕ
  init_prim : Primrec₂ init
  act_prim : Primrec act
  idx_prim : Primrec idx
  ora_prim : Primrec ora
  step_prim : Primrec₂ step
  res_prim : Primrec res

/-- What is printed in a round. -/
def emit (a : ℕ) : List Bool := if a = 1 then [false] else if a = 2 then [true] else []

/-- The next state, with the input `inp` and the oracle X. -/
def Loop.next (W : Loop) (X : ℕ → ℕ) (inp : List Bool) (σ : ℕ) : ℕ :=
  W.step σ (if inp.getD (W.idx σ) false then 1 else 0, X (W.ora σ))

/-- The program with the number e: the fixed part, and behind it e instructions that put e into register 1. -/
def prog (fix : RegisterProgram) (e : ℕ) : RegisterProgram :=
  fix ++ ((List.range e).map (fun i => .increment 1 (fix.length + i + 1)) ++ [.jump 1])

/-- The state of the machine at the beginning of a round. -/
def Inv (L : ℕ) (inp : List Bool) (σ : ℕ) (out : List Bool) (st : RegisterMachineState) : Prop :=
  st.pc = L ∧ st.registers 2 = σ ∧ st.output = out ∧ st.input = inp

/-- A program for the loop: it comes to the first round; from round to round; and in the end it halts. -/
theorem exists_prog (W : Loop) : ∃ (fix : RegisterProgram) (L : ℕ), ∀ (X : ℕ → ℕ) (e : ℕ) (inp : List Bool),
    (∀ n, ∃ st, Relation.ReflTransGen (Next (fun i => some (X i)) (prog fix e)) (initialRegisterMachineState inp n) st ∧
      Inv L inp (W.init n e) [] st) ∧
    (∀ σ out st, Inv L inp σ out st → W.act σ ≠ 0 →
      ∃ st', Relation.TransGen (Next (fun i => some (X i)) (prog fix e)) st st' ∧
        Inv L inp (W.next X inp σ) (out ++ emit (W.act σ)) st') ∧
    (∀ σ out st, Inv L inp σ out st → W.act σ = 0 →
      ∃ st', Relation.ReflTransGen (Next (fun i => some (X i)) (prog fix e)) st st' ∧
        (prog fix e)[st'.pc]? = some .halt ∧ st'.registers 0 = W.res σ ∧ st'.output = out) := by
  obtain ⟨F1, a1, h1⟩ := able₂ W.init_prim 0 1 2 8 (by omega) (by omega) (by omega)
  obtain ⟨F2, a2, h2⟩ := able₁ W.act_prim 2 3 8 (by omega) (by omega)
  obtain ⟨F3, a3, h3⟩ := able₁ W.idx_prim 2 4 8 (by omega) (by omega)
  obtain ⟨F4, a4, h4⟩ := able₁ W.ora_prim 2 6 8 (by omega) (by omega)
  obtain ⟨F5, a5, h5⟩ := able₃ W.step_prim 2 5 7 2 8 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨F6, a6, h6⟩ := able₁ W.res_prim 2 0 8 (by omega) (by omega)
  obtain ⟨c1, d1⟩ := a1 1
  obtain ⟨c2, d2⟩ := a2 (1 + c1.length)
  obtain ⟨c3, d3⟩ := (a3.seq a4) (1 + c1.length + c2.length + 5)
  obtain ⟨c5, d5⟩ := a5 (1 + c1.length + c2.length + 5 + c3.length + 2)
  obtain ⟨c6, d6⟩ := a6 (1 + c1.length + c2.length + 5 + c3.length + 2 + c5.length + 1)
  let L := 1 + c1.length
  let T := L + c2.length
  let U := T + 5 + c3.length
  let H := U + 2 + c5.length + 1
  let tail : RegisterProgram := c1 ++ (c2 ++ (.decrementJump 3 H (T + 1) :: .decrementJump 3 (T + 3) (T + 2) ::
    .decrementJump 3 (T + 4) (T + 5) :: .emitConstant false (T + 5) :: .emitConstant true (T + 5) ::
    (c3 ++ (.readInput 4 5 (U + 1) :: .readOracle 6 7 (U + 2) :: (c5 ++ (.jump L :: (c6 ++ [.halt])))))))
  let fix : RegisterProgram := .jump (tail.length + 1) :: tail
  refine ⟨fix, L, fun X e inp => ?_⟩
  set P := prog fix e with hP
  set O : ℕ → Option ℕ := fun i => some (X i) with hO
  -- the parts stand at their places
  have hAt : At P 0 (fix ++ ((List.range e).map (fun i => .increment 1 (fix.length + i + 1)) ++ [.jump 1])) :=
    fun i _ => by rw [zero_add, hP, prog]
  obtain ⟨p0, p9⟩ := at_append.1 hAt
  obtain ⟨p9, p10⟩ := at_append.1 p9
  obtain ⟨i0, p0⟩ := at_cons.1 p0
  obtain ⟨p1, p0⟩ := at_append.1 p0
  obtain ⟨p2, p0⟩ := at_append.1 p0
  obtain ⟨j1, p0⟩ := at_cons.1 p0
  obtain ⟨j2, p0⟩ := at_cons.1 p0
  obtain ⟨j3, p0⟩ := at_cons.1 p0
  obtain ⟨j4, p0⟩ := at_cons.1 p0
  obtain ⟨j5, p0⟩ := at_cons.1 p0
  obtain ⟨p3, p0⟩ := at_append.1 p0
  obtain ⟨j6, p0⟩ := at_cons.1 p0
  obtain ⟨j7, p0⟩ := at_cons.1 p0
  obtain ⟨p5, p0⟩ := at_append.1 p0
  obtain ⟨j8, p0⟩ := at_cons.1 p0
  obtain ⟨p6, p0⟩ := at_append.1 p0
  have j9 := (at_cons.1 p0).1
  have j10 := (at_cons.1 p10).1
  simp only [zero_add, List.length_map, List.length_range] at i0 p1 p2 j1 j2 j3 j4 j5 p3 j6 j7 p5 j8 p6 j9 p9 j10
  have mv : ∀ {st : RegisterMachineState} {b i}, P[b]? = some i → st.pc = b → P[st.pc]? = some i :=
    fun h1 h2 => fetch h2 h1
  refine ⟨fun n => ?_, fun σ out st hst ha => ?_, fun σ out st hst ha => ?_⟩
  · -- the number e goes into register 1
    have key : ∀ k ≤ e, ∃ st, Relation.ReflTransGen (Next O P) (initialRegisterMachineState inp n) st ∧
        st.pc = fix.length + k ∧ st.registers 0 = n ∧ st.registers 1 = k ∧ st.output = [] ∧ st.input = inp := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨{ initialRegisterMachineState inp n with pc := fix.length }, .single ?_, rfl, rfl, rfl, rfl, rfl⟩
        have := mv (st := initialRegisterMachineState inp n) i0 rfl
        simp [Next, nxt, this, fix]
      | succ k ih =>
        intro hk
        obtain ⟨st, h, q1, q2, q3, q4, q5⟩ := ih (by omega)
        have i1 := p9 k (by simpa using hk)
        rw [List.getElem?_map, List.getElem?_range (by omega)] at i1
        have i1 := mv i1 q1
        refine ⟨{ st with pc := fix.length + k + 1, registers := updateRegister st.registers 1 (st.registers 1 + 1) },
          h.tail (by simp [Next, nxt, i1]), rfl, by simp [upd_apply, q2], by simp [upd_apply, q3], q4, q5⟩
    obtain ⟨st, h, q1, q2, q3, q4, q5⟩ := key e le_rfl
    have i1 := mv j10 q1
    refine ⟨_, (h.tail (b := st) (c := { st with pc := 1 }) (by simp [Next, nxt, i1])).trans
      (d1 O P p1 { st with pc := 1 } rfl), rfl, ?_, q4, q5⟩
    simp [(h1 _).1, q2, q3]
  · obtain ⟨q1, q2, q3, q4⟩ := hst
    -- the action
    have r1 := d2 O P p2 st q1
    set s1 : RegisterMachineState := { st with pc := T, registers := F2 st.registers }
    have b2 : s1.registers 2 = σ := by simp [s1, (h2 _).2 2 (by omega) (by omega), q2]
    have b3 : s1.registers 3 = W.act σ := by simp [s1, (h2 _).1, q2]
    have k1 := mv (st := s1) j1 rfl
    let s2 : RegisterMachineState :=
      { s1 with pc := T + 1, registers := updateRegister s1.registers 3 (W.act σ - 1) }
    have r2 : Next O P s1 s2 := by simp [Next, nxt, k1, b3, ha, s2]
    have k2 := mv (st := s2) j2 rfl
    have b3' : s2.registers 3 = W.act σ - 1 := by simp [s2, upd_apply]
    have act : ∃ s3, Relation.ReflTransGen (Next O P) s2 s3 ∧ s3.pc = T + 5 ∧ s3.registers 2 = σ ∧
        s3.output = out ++ emit (W.act σ) ∧ s3.input = inp := by
      have b2' : s2.registers 2 = σ := by simp [s2, upd_apply, b2]
      have o2 : s2.output = out := q3
      have o3 : s2.input = inp := q4
      by_cases e1 : W.act σ = 1
      · have t1 : Next O P s2 { s2 with pc := T + 3 } := by simp [Next, nxt, k2, b3', e1]
        have t2 : Next O P { s2 with pc := T + 3 } { s2 with pc := T + 5, output := s2.output ++ [false] } := by
          have := mv (st := { s2 with pc := T + 3 }) j4 rfl
          simp [Next, nxt, this]
        exact ⟨_, (Relation.ReflTransGen.single t1).tail t2, rfl, b2', by simp [emit, e1, o2], o3⟩
      · let s3 : RegisterMachineState :=
          { s2 with pc := T + 2, registers := updateRegister s2.registers 3 (W.act σ - 1 - 1) }
        have t1 : Next O P s2 s3 := by
          simp [Next, nxt, k2, b3', s3, show W.act σ - 1 ≠ 0 by omega]
        have b2'' : s3.registers 2 = σ := by simp [s3, upd_apply, b2']
        have b3'' : s3.registers 3 = W.act σ - 1 - 1 := by simp [s3, upd_apply]
        have k3 := mv (st := s3) j3 rfl
        by_cases e2 : W.act σ = 2
        · have t2 : Next O P s3 { s3 with pc := T + 4 } := by simp [Next, nxt, k3, b3'', e2]
          have t3 : Next O P { s3 with pc := T + 4 } { s3 with pc := T + 5, output := s3.output ++ [true] } := by
            have := mv (st := { s3 with pc := T + 4 }) j5 rfl
            simp [Next, nxt, this]
          exact ⟨_, ((Relation.ReflTransGen.single t1).tail t2).tail t3, rfl, b2'', by simp [emit, e2, s3, o2], o3⟩
        · have t2 : Next O P s3 { s3 with pc := T + 5, registers := updateRegister s3.registers 3 (W.act σ - 1 - 1 - 1) } := by
            simp [Next, nxt, k3, b3'', show W.act σ - 1 - 1 ≠ 0 by omega]
          exact ⟨_, (Relation.ReflTransGen.single t1).tail t2, rfl, by simp [upd_apply, b2''],
            by simp [emit, e1, e2, s3, o2], o3⟩
    obtain ⟨s3, r3, w1, w2, w3, w4⟩ := act
    -- the input bit and the value of the oracle
    have r4 := d3 O P p3 s3 w1
    set s4 : RegisterMachineState := { s3 with pc := U, registers := F4 (F3 s3.registers) }
    have x2 : s4.registers 2 = σ := by
      simp [s4, (h4 _).2 2 (by omega) (by omega), (h3 _).2 2 (by omega) (by omega), w2]
    have x4 : s4.registers 4 = W.idx σ := by simp [s4, (h4 _).2 4 (by omega) (by omega), (h3 _).1, w2]
    have x6 : s4.registers 6 = W.ora σ := by
      simp [s4, (h4 _).1, (h3 _).2 2 (by omega) (by omega), w2]
    let β : ℕ := if inp.getD (W.idx σ) false then 1 else 0
    let s5 : RegisterMachineState := { s4 with pc := U + 1, registers := updateRegister s4.registers 5 β }
    have r5 : Next O P s4 s5 := by
      have := mv (st := s4) j6 rfl
      have e : s4.input = inp := w4
      simp [Next, nxt, this, x4, s5, e, β]
    let s6 : RegisterMachineState :=
      { s5 with pc := U + 2, registers := updateRegister s5.registers 7 (X (W.ora σ)) }
    have x6' : s5.registers 6 = W.ora σ := by simp [s5, upd_apply, x6]
    have r6 : Next O P s5 s6 := by
      have := mv (st := s5) j7 rfl
      simp [Next, nxt, this, x6', s6, O]
    -- the next state
    have r7 := d5 O P p5 s6 rfl
    set s7 : RegisterMachineState := { s6 with pc := U + 2 + c5.length, registers := F5 s6.registers }
    have r8 : Next O P s7 { s7 with pc := L } := by
      have := mv (st := s7) j8 rfl
      simp [Next, nxt, this]
    refine ⟨_, (Relation.TransGen.tail' r1 r2).trans_left
      (r3.trans (r4.trans ((((Relation.ReflTransGen.single r5).tail r6).trans r7).tail r8))), rfl, ?_, w3, w4⟩
    change F5 s6.registers 2 = _
    rw [(h5 _).1]
    simp [s6, s5, upd_apply, x2, Loop.next, β]
  · obtain ⟨q1, q2, q3, q4⟩ := hst
    have r1 := d2 O P p2 st q1
    set s1 : RegisterMachineState := { st with pc := T, registers := F2 st.registers }
    have b2 : s1.registers 2 = σ := by simp [s1, (h2 _).2 2 (by omega) (by omega), q2]
    have b3 : s1.registers 3 = 0 := by simp [s1, (h2 _).1, q2, ha]
    have k1 := mv (st := s1) j1 rfl
    have r2 : Next O P s1 { s1 with pc := H } := by simp [Next, nxt, k1, b3]
    have r3 := d6 O P p6 { s1 with pc := H } rfl
    refine ⟨_, (r1.tail r2).trans r3, j9, ?_, q3⟩
    simp only [(h6 _).1, b2]

#print axioms Machine6.exists_prog

/-- State and printed string after k rounds. -/
def Loop.after (W : Loop) (X : ℕ → ℕ) (inp : List Bool) (σ : ℕ) : ℕ → ℕ × List Bool
  | 0 => (σ, [])
  | k + 1 => (W.next X inp (W.after X inp σ k).1, (W.after X inp σ k).2 ++ emit (W.act (W.after X inp σ k).1))

/-- The program halts exactly if the loop does, with the same result and the same printed string. -/
theorem exists_prog_iff (W : Loop) : ∃ fix : RegisterProgram, ∀ (X : ℕ → ℕ) (e : ℕ) (inp : List Bool) (n v : ℕ)
    (out : List Bool),
    (∃ fuel st, runRegisterMachineFuel (fun i => some (X i)) fuel (prog fix e) (initialRegisterMachineState inp n) =
        some st ∧ st.registers 0 = v ∧ st.output = out) ↔
      ∃ k, (∀ j < k, W.act (W.after X inp (W.init n e) j).1 ≠ 0) ∧ W.act (W.after X inp (W.init n e) k).1 = 0 ∧
        v = W.res (W.after X inp (W.init n e) k).1 ∧ out = (W.after X inp (W.init n e) k).2 := by
  obtain ⟨fix, L, h⟩ := exists_prog W
  refine ⟨fix, fun X e inp n v out => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h X e inp
  obtain ⟨st0, r0, i0⟩ := h1 n
  -- as long as the loop goes on, so does the program
  have go : ∀ k, (∀ j < k, W.act (W.after X inp (W.init n e) j).1 ≠ 0) →
      ∃ st, Relation.ReflTransGen (Next (fun i => some (X i)) (prog fix e)) st0 st ∧
        (∀ f r, runRegisterMachineFuel (fun i => some (X i)) f (prog fix e) st0 = some r →
          ∃ g, g + k ≤ f ∧ runRegisterMachineFuel (fun i => some (X i)) g (prog fix e) st = some r) ∧
        Inv L inp (W.after X inp (W.init n e) k).1 (W.after X inp (W.init n e) k).2 st := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨st0, .refl, fun f r hr => ⟨f, le_rfl, hr⟩, i0⟩
    | succ k ih =>
      intro hk
      obtain ⟨st, r, hs, hi⟩ := ih fun j hj => hk j (by omega)
      obtain ⟨st', r', hi'⟩ := h2 _ _ st hi (hk k k.lt_succ_self)
      refine ⟨st', r.trans r'.to_reflTransGen, fun f x hx => ?_, hi'⟩
      obtain ⟨g, hg, hx⟩ := hs f x hx
      obtain ⟨g', hg', hx⟩ := run_of_steps r' hx
      exact ⟨g', by omega, hx⟩
  have halts : ∀ st : RegisterMachineState, (prog fix e)[st.pc]? = some .halt → ∀ f,
      runRegisterMachineFuel (fun i => some (X i)) (f + 1) (prog fix e) st = some st := fun st hst f => by
    rw [run_succ, ite_eq_left hst]
  -- a program that halts gives its result
  have fin : ∀ k, (∀ j < k, W.act (W.after X inp (W.init n e) j).1 ≠ 0) →
      W.act (W.after X inp (W.init n e) k).1 = 0 → ∃ st, Relation.ReflTransGen
        (Next (fun i => some (X i)) (prog fix e)) (initialRegisterMachineState inp n) st ∧
        (prog fix e)[st.pc]? = some .halt ∧ st.registers 0 = W.res (W.after X inp (W.init n e) k).1 ∧
        st.output = (W.after X inp (W.init n e) k).2 := by
    intro k hk h0
    obtain ⟨st, r, -, hi⟩ := go k hk
    obtain ⟨st', r', q⟩ := h3 _ _ st hi h0
    exact ⟨st', r0.trans (r.trans r'), q⟩
  have uniq : ∀ {a st st' : RegisterMachineState} {f}, Relation.ReflTransGen
      (Next (fun i => some (X i)) (prog fix e)) a st → (prog fix e)[st.pc]? = some .halt →
      runRegisterMachineFuel (fun i => some (X i)) f (prog fix e) a = some st' → st' = st := by
    intro a st st' f hr hh hf
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hr with rfl | ht
    · cases f with
      | zero => simp [runRegisterMachineFuel] at hf
      | succ f => rw [halts _ hh] at hf; exact (Option.some.inj hf).symm
    · obtain ⟨g, -, hg⟩ := run_of_steps ht hf
      cases g with
      | zero => simp [runRegisterMachineFuel] at hg
      | succ g => rw [halts _ hh] at hg; exact (Option.some.inj hg).symm
  constructor
  · rintro ⟨f, st, hf, rfl, rfl⟩
    by_cases hex : ∃ k, W.act (W.after X inp (W.init n e) k).1 = 0
    · classical
      refine ⟨Nat.find hex, fun j hj => Nat.find_min hex hj, Nat.find_spec hex, ?_⟩
      obtain ⟨st', r, hh, q1, q2⟩ := fin _ (fun j hj => Nat.find_min hex hj) (Nat.find_spec hex)
      rw [uniq r hh hf]
      exact ⟨q1, q2⟩
    · push Not at hex
      exfalso
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 r0 with he | ht
      · obtain ⟨_, _, hs, _⟩ := go (f + 1) fun j _ => hex j
        obtain ⟨g, hg, -⟩ := hs f st (he ▸ hf)
        omega
      · obtain ⟨g, -, hg⟩ := run_of_steps ht hf
        obtain ⟨_, _, hs, _⟩ := go (g + 1) fun j _ => hex j
        obtain ⟨g', hg', -⟩ := hs g st hg
        omega
  · rintro ⟨k, hk, h0, rfl, rfl⟩
    obtain ⟨st, r, hh, q1, q2⟩ := fin k hk h0
    obtain ⟨g, hg⟩ := run_of_reach r (halts st hh 0)
    exact ⟨g, st, hg, q1, q2⟩

#print axioms Machine6.exists_prog_iff

end Machine6
