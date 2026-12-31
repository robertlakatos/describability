import Bridge6

/-!
# The register machine of `Challenge6.lean` computes the primitive recursive functions

The interpreter `runRegisterMachineFuel` is described by single steps (`nxt`), and programs are put together from blocks:
`Able F` says that some block of code, placed anywhere in a program, changes the registers by F and goes on behind
its last instruction. `cmp_of_prim`: every primitive recursive function of several numbers is computed by a block.
-/

open Part6

namespace Machine6

/-- One step of the machine; none if it halts or has no next step. -/
def nxt (O : ℕ → Option ℕ) (P : RegisterProgram) (st : RegisterMachineState) : Option RegisterMachineState :=
  match P[st.pc]? with
  | none => none
  | some .halt => none
  | some (.jump t) => some { st with pc := t }
  | some (.increment r t) => some { st with pc := t, registers := updateRegister st.registers r (st.registers r + 1) }
  | some (.decrementJump r z t) =>
      if st.registers r = 0 then some { st with pc := z }
      else some { st with pc := t, registers := updateRegister st.registers r (st.registers r - 1) }
  | some (.readInput i r t) =>
      some { st with
        pc := t
        registers := updateRegister st.registers r (if st.input.getD (st.registers i) false then 1 else 0) }
  | some (.emitConstant b t) => some { st with pc := t, output := st.output ++ [b] }
  | some (.emitRegister r t) =>
      some { st with pc := t, output := st.output ++ [decide (st.registers r ≠ 0)] }
  | some (.readOracle i r t) =>
      (O (st.registers i)).map fun v => { st with pc := t, registers := updateRegister st.registers r v }

/-- The interpreter, step by step. -/
theorem run_succ (O : ℕ → Option ℕ) (P : RegisterProgram) (f : ℕ) (st : RegisterMachineState) :
    runRegisterMachineFuel O (f + 1) P st =
      if P[st.pc]? = some .halt then some st else (nxt O P st).bind (runRegisterMachineFuel O f P) := by
  rw [runRegisterMachineFuel, nxt]
  cases h : P[st.pc]? with
  | none => simp
  | some i =>
    cases i with
    | decrementJump r z t => by_cases h0 : st.registers r = 0 <;> simp [h0]
    | readOracle i r t => cases hO : O (st.registers i) <;> simp [hO]
    | _ => simp

#print axioms Machine6.run_succ

/-- More fuel does not change the result. -/
theorem run_more (O : ℕ → Option ℕ) (P : RegisterProgram) (f d : ℕ) : ∀ a b,
    runRegisterMachineFuel O f P a = some b → runRegisterMachineFuel O (f + d) P a = some b := by
  induction f with
  | zero => intro a b hb; simp [runRegisterMachineFuel] at hb
  | succ f ih =>
    intro a b hb
    rw [show f + 1 + d = f + d + 1 by omega, run_succ]
    rw [run_succ] at hb
    split_ifs at hb ⊢ with h
    · exact hb
    · obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.1 hb
      exact Option.bind_eq_some_iff.2 ⟨c, hc, ih c b hb⟩

#print axioms Machine6.run_more

/-- One step leads from the first state to the second. -/
def Next (O : ℕ → Option ℕ) (P : RegisterProgram) (a b : RegisterMachineState) : Prop := nxt O P a = some b

/-- Where there is a next step, the program does not halt. -/
theorem not_halt_of_next {O P a b} (h : Next O P a b) : P[a.pc]? ≠ some .halt := by
  intro hh
  simp [Next, nxt, hh] at h

#print axioms Machine6.not_halt_of_next

/-- A state from which the machine halts halts also from every later state, sooner. -/
theorem run_of_steps {O P a b} (h : Relation.TransGen (Next O P) a b) {f : ℕ} {r : RegisterMachineState}
    (hr : runRegisterMachineFuel O f P a = some r) : ∃ g < f, runRegisterMachineFuel O g P b = some r := by
  have one : ∀ {a b f}, Next O P a b → runRegisterMachineFuel O f P a = some r →
      ∃ g < f, runRegisterMachineFuel O g P b = some r := by
    intro a b f hab hf
    cases f with
    | zero => simp [runRegisterMachineFuel] at hf
    | succ f =>
      rw [run_succ, ite_eq_right (not_halt_of_next hab), show nxt O P a = some b from hab] at hf
      exact ⟨f, f.lt_succ_self, hf⟩
  induction h with
  | single h => exact one h hr
  | tail _ h ih =>
    obtain ⟨g, hg, h1⟩ := ih
    obtain ⟨g', hg', h2⟩ := one h h1
    exact ⟨g', hg'.trans hg, h2⟩

#print axioms Machine6.run_of_steps

/-- If the machine halts from a later state, it halts from the earlier one. -/
theorem run_of_reach {O P a b} (h : Relation.ReflTransGen (Next O P) a b) {f : ℕ} {r : RegisterMachineState}
    (hr : runRegisterMachineFuel O f P b = some r) : ∃ g, runRegisterMachineFuel O g P a = some r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨f, hr⟩
  | head h _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g + 1, by rw [run_succ, ite_eq_right (not_halt_of_next h), show nxt O P _ = some _ from h]; exact hg⟩

#print axioms Machine6.run_of_reach

/-! ## Blocks of code -/

/-- The block stands in the program from place b on. -/
def At (P : RegisterProgram) (b : ℕ) (code : List RegisterInstruction) : Prop :=
  ∀ i < code.length, P[b + i]? = code[i]?

/-- A block made of two. -/
theorem at_append {P b c d} : At P b (c ++ d) ↔ At P b c ∧ At P (b + c.length) d := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp; omega), List.getElem?_append_left hi]
    · rw [add_assoc, h (c.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
      simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hc : i < c.length
    · rw [h1 i hc, List.getElem?_append_left hc]
    · rw [List.length_append] at hi
      have := h2 (i - c.length) (by omega)
      rw [List.getElem?_append_right (by omega), ← this]
      congr 1; omega

#print axioms Machine6.at_append

/-- A block that begins with an instruction. -/
theorem at_cons {P b i d} : At P b (i :: d) ↔ P[b]? = some i ∧ At P (b + 1) d := by
  rw [show i :: d = [i] ++ d from rfl, at_append]
  simp [At]

#print axioms Machine6.at_cons

/-- The block, standing at place b, changes the registers by F and goes on behind its end. -/
def Does (b : ℕ) (code : List RegisterInstruction) (F : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∀ O P, At P b code → ∀ st : RegisterMachineState, st.pc = b →
    Relation.ReflTransGen (Next O P) st { st with pc := b + code.length, registers := F st.registers }

/-- For every place there is a block that changes the registers by F. -/
def Able (F : (ℕ → ℕ) → ℕ → ℕ) : Prop := ∀ b, ∃ code, Does b code F

/-- The instruction at the place where the machine stands. -/
theorem fetch {P : RegisterProgram} {st : RegisterMachineState} {b : ℕ} {i : RegisterInstruction} (h : st.pc = b)
    (hp : P[b]? = some i) : P[st.pc]? = some i := h ▸ hp

#print axioms Machine6.fetch

/-- The empty block. -/
theorem able_id : Able fun ρ => ρ := fun b => ⟨[], fun O P _ st h => by subst h; exact .refl⟩

#print axioms Machine6.able_id

/-- Two blocks, one after the other. -/
theorem Able.seq {F G} (hF : Able F) (hG : Able G) : Able fun ρ => G (F ρ) := fun b => by
  obtain ⟨c, hc⟩ := hF b
  obtain ⟨d, hd⟩ := hG (b + c.length)
  refine ⟨c ++ d, fun O P hP st h => ?_⟩
  obtain ⟨h1, h2⟩ := at_append.1 hP
  refine (hc O P h1 st h).trans ?_
  have := hd O P h2 { st with pc := b + c.length, registers := F st.registers } rfl
  simpa [add_assoc] using this

#print axioms Machine6.Able.seq

/-- Adding one to a register. -/
theorem able_inc (r : ℕ) : Able fun ρ => updateRegister ρ r (ρ r + 1) := fun b =>
  ⟨[.increment r (b + 1)], fun O P hP st h => by
    refine .single ?_
    have := fetch h (at_cons.1 hP).1
    simp [Next, nxt, this]⟩

#print axioms Machine6.able_inc

/-- “As long as register r is not zero, take one away and do the block B.” B does not change r; G is the result, given
by its two equations. -/
theorem Able.loop {B G} (hB : Able B) (r : ℕ) (hr : ∀ ρ, B ρ r = ρ r) (h0 : ∀ ρ, ρ r = 0 → G ρ = ρ)
    (h1 : ∀ ρ, ρ r ≠ 0 → G ρ = G (B (updateRegister ρ r (ρ r - 1)))) : Able G := fun b => by
  obtain ⟨c, hc⟩ := hB (b + 1)
  refine ⟨.decrementJump r (b + (c.length + 2)) (b + 1) :: (c ++ [.jump b]), fun O P hP st h => ?_⟩
  obtain ⟨p1, hP'⟩ := at_cons.1 hP
  obtain ⟨p2, p3⟩ := at_append.1 hP'
  have p3 := (at_cons.1 p3).1
  simp only [List.length_cons, List.length_append, List.length_nil, zero_add, add_assoc, one_add_one_eq_two]
  generalize hn : st.registers r = n
  induction n generalizing st with
  | zero =>
    refine .single ?_
    have p1' := fetch h p1
    simp [Next, nxt, p1', hn, h0 _ hn]
  | succ n ih =>
    have s1 : Next O P st { st with pc := b + 1, registers := updateRegister st.registers r (st.registers r - 1) } := by
      have p1' := fetch h p1
      simp [Next, nxt, p1', hn]
    refine .head s1 ((hc O P p2 _ rfl).trans ?_)
    refine .head (b := { st with pc := b, registers := B (updateRegister st.registers r (st.registers r - 1)) }) ?_ ?_
    · simp [Next, nxt, p3]
    · have := ih { st with pc := b, registers := B (updateRegister st.registers r (st.registers r - 1)) } rfl
        (by simp [hr, updateRegister, hn])
      rw [h1 st.registers (by omega)]
      exact this

#print axioms Machine6.Able.loop

/-- The value of a register after a change. -/
theorem upd_apply (ρ : ℕ → ℕ) (i v j : ℕ) : updateRegister ρ i v j = if j = i then v else ρ j := rfl

#print axioms Machine6.upd_apply

/-- Setting a register to zero. -/
theorem able_clear (r : ℕ) : Able fun ρ => updateRegister ρ r 0 := by
  refine able_id.loop r (fun _ => rfl) (fun ρ h => ?_) fun ρ h => ?_
  · funext j; rw [upd_apply]; split_ifs with hj
    · rw [hj, h]
    · rfl
  · funext j; simp only [upd_apply]; split_ifs <;> rfl

#print axioms Machine6.able_clear

/-- Moving the contents of a register to another one, where they are added. -/
theorem able_move {a d : ℕ} (h : a ≠ d) :
    Able fun ρ => updateRegister (updateRegister ρ d (ρ d + ρ a)) a 0 := by
  refine (able_inc d).loop a (fun ρ => ?_) (fun ρ h0 => ?_) fun ρ h0 => ?_
  · simp [upd_apply, h]
  · funext j; simp only [upd_apply]; split_ifs with h1 h2 <;> simp_all
  · funext j; simp only [upd_apply]; split_ifs <;> simp_all <;> omega

#print axioms Machine6.able_move

/-- Moving the contents of a register to two others, where they are added. -/
theorem able_dup {a d t : ℕ} (h : a ≠ d) (h' : a ≠ t) (hd : d ≠ t) : Able fun ρ =>
    updateRegister (updateRegister (updateRegister ρ d (ρ d + ρ a)) t (ρ t + ρ a)) a 0 := by
  refine ((able_inc d).seq (able_inc t)).loop a (fun ρ => ?_) (fun ρ h0 => ?_) fun ρ h0 => ?_
  · simp [upd_apply, h, h']
  · funext j; simp only [upd_apply]; split_ifs <;> simp_all
  · funext j; simp only [upd_apply]; split_ifs <;> simp_all <;> omega

#print axioms Machine6.able_dup

/-- Copying a register. The register t is used and is zero in the end. -/
theorem able_copy {a d t : ℕ} (h : a ≠ d) (h' : a ≠ t) (hd : d ≠ t) :
    Able fun ρ => updateRegister (updateRegister ρ d (ρ a)) t 0 := by
  have := (((able_clear d).seq (able_clear t)).seq (able_dup h h' hd)).seq (able_move h'.symm)
  convert this using 2 with ρ
  funext j; simp only [upd_apply]; split_ifs <;> simp_all

#print axioms Machine6.able_copy

/-! ## Primitive recursive functions -/

/-- A function of n numbers is computed by blocks: the arguments are in given registers below s, the result goes to a
register below s, and no other register below s changes. -/
def Cmp {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (args : Fin n → ℕ) (out s : ℕ), (∀ i, args i < s) → out < s →
    ∃ F, Able F ∧ ∀ ρ, F ρ out = f (List.Vector.ofFn fun i => ρ (args i)) ∧ ∀ r < s, r ≠ out → F ρ r = ρ r

/-- Copying an argument. -/
theorem cmp_get {n : ℕ} (i : Fin n) : Cmp fun v : List.Vector ℕ n => v.get i := by
  intro args out s ha ho
  have hi := ha i
  refine ⟨_, ((able_copy (a := args i) (d := s) (t := s + 1) (by omega) (by omega) (by omega)).seq
    (able_clear out)).seq (able_move (a := s) (d := out) (by omega)), fun ρ => ⟨?_, fun r hr hne => ?_⟩⟩
  · have e1 : out ≠ s := by omega
    have e2 : s ≠ out := by omega
    simp [upd_apply, e1, e2]
  · have e1 : r ≠ s := by omega
    have e2 : r ≠ s + 1 := by omega
    simp [upd_apply, hne, e1, e2]

#print axioms Machine6.cmp_get

/-- The successor. -/
theorem cmp_succ : Cmp fun v : List.Vector ℕ 1 => v.head.succ := by
  intro args out s ha ho
  obtain ⟨F, hF, h⟩ := cmp_get (0 : Fin 1) args out s ha ho
  refine ⟨_, hF.seq (able_inc out), fun ρ => ⟨?_, fun r hr hne => ?_⟩⟩
  · simp [upd_apply, (h ρ).1]
  · simp [upd_apply, hne, (h ρ).2 r hr hne]

#print axioms Machine6.cmp_succ

/-- Composition. -/
theorem cmp_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ) (hf : Cmp f)
    (hg : ∀ i, Cmp (g i)) : Cmp fun a => f (List.Vector.ofFn fun i => g i a) := by
  intro args out s ha ho
  -- the values of the inner functions go to the registers s, s + 1, …, s + n - 1
  have key : ∀ k ≤ n, ∃ F, Able F ∧ ∀ ρ, (∀ i : Fin n, i.val < k →
      F ρ (s + i) = g i (List.Vector.ofFn fun i => ρ (args i))) ∧ ∀ r < s, F ρ r = ρ r := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨_, able_id, fun ρ => ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨F, hF, h⟩ := ih (by omega)
      obtain ⟨G, hG, h'⟩ := hg ⟨k, hk⟩ args (s + k) (s + k + 1) (fun i => by have := ha i; omega) (by omega)
      refine ⟨_, hF.seq hG, fun ρ => ⟨fun i hi => ?_, fun r hr => ?_⟩⟩
      · have e : (fun i => F ρ (args i)) = fun i => ρ (args i) := funext fun i => (h ρ).2 _ (ha i)
        by_cases hik : i.val = k
        · have : i = ⟨k, hk⟩ := Fin.ext hik
          subst this
          rw [(h' (F ρ)).1, e]
        · rw [(h' (F ρ)).2 _ (by omega) (by omega), (h ρ).1 i (by omega)]
      · rw [(h' (F ρ)).2 r (by omega) (by omega), (h ρ).2 r hr]
  obtain ⟨F, hF, h⟩ := key n le_rfl
  obtain ⟨G, hG, h'⟩ := hf (fun i => s + i) out (s + n) (fun i => by omega) (by omega)
  refine ⟨_, hF.seq hG, fun ρ => ⟨?_, fun r hr hne => ?_⟩⟩
  · rw [(h' (F ρ)).1]
    congr 1
    exact congrArg _ (funext fun i => (h ρ).1 i i.isLt)
  · rw [(h' (F ρ)).2 r (by omega) hne, (h ρ).2 r hr]

#print axioms Machine6.cmp_comp

/-- Primitive recursion. -/
theorem cmp_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ} (hf : Cmp f) (hg : Cmp g) :
    Cmp fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  intro args out s ha ho
  -- registers: s counts down, s + 1 is y, s + 2 the value so far
  obtain ⟨F1, a1, h1⟩ := hf (fun i => args i.succ) (s + 2) (s + 3) (fun i => by have := ha i.succ; omega) (by omega)
  obtain ⟨F2, a2, h2⟩ := cmp_get (0 : Fin (n + 1)) args s (s + 3) (fun i => by have := ha i; omega) (by omega)
  obtain ⟨F3, a3, h3⟩ := hg (Fin.cons (s + 1) (Fin.cons (s + 2) fun i => args i.succ)) (s + 2) (s + 3) (by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp
    · simp
    · have := ha i.succ
      simp only [Fin.cons_succ]; omega) (by omega)
  obtain ⟨F4, a4, h4⟩ := cmp_get (0 : Fin 1) (fun _ => s + 2) out (s + 3) (by simp) (by omega)
  let B : (ℕ → ℕ) → ℕ → ℕ := fun ρ => updateRegister (F3 ρ) (s + 1) (F3 ρ (s + 1) + 1)
  have aB : Able B := a3.seq (able_inc (s + 1))
  have hBs : ∀ ρ, B ρ s = ρ s := fun ρ => by
    simp only [B, upd_apply]
    rw [ite_eq_right (by omega), (h3 ρ).2 s (by omega) (by omega)]
  let T : (ℕ → ℕ) → ℕ → ℕ := fun σ => B (updateRegister σ s (σ s - 1))
  have hTs : ∀ σ, T σ s = σ s - 1 := fun σ => by simp [T, hBs, upd_apply]
  have aL : Able fun ρ => T^[ρ s] ρ := by
    refine aB.loop s hBs (fun ρ h => by rw [h]; rfl) fun ρ h => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    change _ = T^[T ρ s] (T ρ)
    rw [hTs, hm]
    rfl
  refine ⟨_, (((a1.seq a2).seq (able_clear (s + 1))).seq aL).seq a4, fun ρ => ?_⟩
  let σ : ℕ → ℕ := updateRegister (F2 (F1 ρ)) (s + 1) 0
  let v : List.Vector ℕ n := List.Vector.ofFn fun i => ρ (args i.succ)
  -- before the loop
  have e0 : ∀ r < s, σ r = ρ r := fun r hr => by
    simp only [σ, upd_apply]
    rw [ite_eq_right (by omega), (h2 _).2 r (by omega) (by omega), (h1 ρ).2 r (by omega) (by omega)]
  have e1 : σ s = ρ (args 0) := by
    simp only [σ, upd_apply]
    rw [ite_eq_right (by omega), (h2 _).1]
    have := ha 0
    simp [(h1 ρ).2 (args 0) (by omega) (by omega)]
  have e2 : σ (s + 2) = f v := by
    simp only [σ, upd_apply]
    rw [ite_eq_right (by omega), (h2 _).2 _ (by omega) (by omega), (h1 ρ).1]
  -- after k rounds
  have key : ∀ k, (∀ r < s, T^[k] σ r = ρ r) ∧ T^[k] σ (s + 1) = k ∧
      T^[k] σ (s + 2) = Nat.rec (f v) (fun y IH => g (y ::ᵥ IH ::ᵥ v)) k := by
    intro k
    induction k with
    | zero => exact ⟨e0, by simp [σ, upd_apply], e2⟩
    | succ k ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply']
      set τ := T^[k] σ
      let τ' := updateRegister τ s (τ s - 1)
      have t1 : ∀ r, r ≠ s → τ' r = τ r := fun r hr => by simp [τ', upd_apply, hr]
      have hF := h3 τ'
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · change B τ' r = _
        simp only [B, upd_apply]
        rw [ite_eq_right (by omega), hF.2 r (by omega) (by omega), t1 r (by omega), i1 r hr]
      · change B τ' (s + 1) = _
        simp only [B, upd_apply, ite_true]
        rw [hF.2 _ (by omega) (by omega), t1 _ (by omega), i2]
      · change B τ' (s + 2) = _
        simp only [B, upd_apply]
        rw [ite_eq_right (by omega), hF.1]
        change g _ = g _
        congr 1
        refine List.Vector.ext fun i => ?_
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
        · simp [t1, i2]
        · simp only [Fin.cons_succ, Fin.cons_zero, List.Vector.get_ofFn, List.Vector.get_cons_succ,
            List.Vector.get_cons_zero, t1 (s + 2) (by omega), i3]
        · have := ha i.succ
          simp [t1 (args i.succ) (by omega), i1 _ this, v]
  constructor
  · rw [(h4 _).1]
    have := (key (ρ (args 0))).2.2
    change (List.Vector.ofFn fun i : Fin 1 => (T^[σ s] σ) (s + 2)).get 0 = _
    rw [List.Vector.get_ofFn, e1, this]
    simp [List.Vector.ofFn, List.Vector.tail_cons, v]
  · intro r hr hne
    rw [(h4 _).2 r (by omega) hne]
    exact (key (σ s)).1 r hr

#print axioms Machine6.cmp_prec

/-- Every primitive recursive function of n numbers is computed by a block. -/
theorem cmp_of_prim {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Primrec f) : Cmp f := by
  have h := Nat.Primrec'.of_prim hf
  clear hf
  induction h with
  | zero =>
    intro args out s ha ho
    exact ⟨_, able_clear out, fun ρ => ⟨by simp [upd_apply], fun r _ hne => by simp [upd_apply, hne]⟩⟩
  | succ => exact cmp_succ
  | get i => exact cmp_get i
  | comp g _ _ ih1 ih2 => exact cmp_comp g ih1 ih2
  | prec _ _ ih1 ih2 => exact cmp_prec ih1 ih2

#print axioms Machine6.cmp_of_prim

end Machine6
