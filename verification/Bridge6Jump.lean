import Bridge6Numbering
import Bridge6b
import PaperB
import Bridge3Oracle

/-!
# The jump of `Challenge6b.lean` and that of the repository

`OracleProgramHalts x e` lets the register program e run on finite initial segments of the oracle x. This is the same as
running it on the whole of x (`halts_iff`). The set of these e and the jump of the repository (`JumpSet`) reduce to each
other by computable functions, so that being high means the same on both sides (`highOracle_iff`).
-/

open Part6 Describability
open Describability.Oracle Describability.Hyper Describability.HighOracle

namespace Machine6

/-- A larger oracle does not change a step that was possible. -/
theorem nxt_mono {O O' : ℕ → Option ℕ} (h : ∀ i v, O i = some v → O' i = some v) (P : RegisterProgram)
    {a b : RegisterMachineState} (hn : nxt O P a = some b) : nxt O' P a = some b := by
  unfold nxt at hn ⊢
  split at hn <;> try exact hn
  obtain ⟨v, hv, hn⟩ := Option.map_eq_some_iff.1 hn
  exact Option.map_eq_some_iff.2 ⟨v, h _ _ hv, hn⟩

#print axioms Machine6.nxt_mono

/-- Nor a finished run. -/
theorem run_mono {O O' : ℕ → Option ℕ} (h : ∀ i v, O i = some v → O' i = some v) (P : RegisterProgram) (f : ℕ) :
    ∀ a b, runRegisterMachineFuel O f P a = some b → runRegisterMachineFuel O' f P a = some b := by
  induction f with
  | zero => intro a b hb; simp [runRegisterMachineFuel] at hb
  | succ f ih =>
    intro a b hb
    rw [run_succ] at hb ⊢
    split_ifs at hb ⊢ with hh
    · exact hb
    · obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.1 hb
      exact Option.bind_eq_some_iff.2 ⟨c, nxt_mono h P hc, ih c b hb⟩

#print axioms Machine6.run_mono

/-- The initial segments of x are oracles contained in x. -/
theorem seg_le (x : NatBehaviour) (n i v : ℕ) (h : (natPrefix x n)[i]? = some v) : some (x i) = some v := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [← h]
  simp [natPrefix]

#print axioms Machine6.seg_le

/-- An initial segment is contained in the longer ones. -/
theorem seg_mono (x : NatBehaviour) {n m : ℕ} (hnm : n ≤ m) (i v : ℕ) (h : (natPrefix x n)[i]? = some v) :
    (natPrefix x m)[i]? = some v := by
  have h1 := seg_le x n i v h
  have hi : i < n := by
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
    simpa [natPrefix] using hi
  rw [← h1]
  simp [natPrefix, hi.trans_le hnm]

#print axioms Machine6.seg_mono

/-- A run with the whole oracle uses only an initial segment of it. -/
theorem run_seg (x : NatBehaviour) (P : RegisterProgram) (f : ℕ) : ∀ a b,
    runRegisterMachineFuel (fun i => some (x i)) f P a = some b →
      ∃ n, runRegisterMachineFuel (fun i => (natPrefix x n)[i]?) f P a = some b := by
  induction f with
  | zero => intro a b hb; simp [runRegisterMachineFuel] at hb
  | succ f ih =>
    intro a b hb
    rw [run_succ] at hb
    split_ifs at hb with hh
    · exact ⟨0, by rw [run_succ, ite_eq_left hh]; exact hb⟩
    · obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.1 hb
      obtain ⟨n, hn⟩ := ih c b hb
      have h1 : ∃ m, nxt (fun i => (natPrefix x m)[i]?) P a = some c := by
        unfold nxt at hc ⊢
        split at hc
        all_goals first
          | exact ⟨0, hc⟩
          | (rename_i i t u _
             refine ⟨a.registers i + 1, ?_⟩
             have : (natPrefix x (a.registers i + 1))[a.registers i]? = some (x (a.registers i)) := by
               simp [natPrefix]
             simpa [this] using hc)
      obtain ⟨m, hm⟩ := h1
      refine ⟨max m n, ?_⟩
      rw [run_succ, ite_eq_right hh]
      exact Option.bind_eq_some_iff.2 ⟨c, nxt_mono (seg_mono x (le_max_left m n)) P hm,
        run_mono (seg_mono x (le_max_right m n)) P f c b hn⟩

#print axioms Machine6.run_seg

/-- Halting on some initial segment is halting with the oracle x. -/
theorem halts_iff (x : NatBehaviour) (e : ℕ) : OracleProgramHalts x e ↔ ∃ f s,
    runRegisterMachineFuel (fun i => some (x i)) f (registerProgramAt e) (initialRegisterMachineState [] 0) =
      some s := by
  constructor
  · rintro ⟨n, f, b, h⟩
    obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨f, s, run_mono (seg_le x n) _ f _ s hs⟩
  · rintro ⟨f, s, hs⟩
    obtain ⟨n, hn⟩ := run_seg x _ f _ s hs
    exact ⟨n, f, _, by rw [runOracleProgramFuel]; exact Option.map_eq_some_iff.2 ⟨s, hn, rfl⟩⟩

#print axioms Machine6.halts_iff

/-- The programs that halt can be enumerated with the oracle. -/
theorem sig_halts (x : NatBehaviour) : Sig x fun e : ℕ => OracleProgramHalts x e := by
  let G : List ℕ → ℕ → Option ℕ := fun l i => l[i]?
  have hG : Primrec₂ G := Primrec.list_getElem?.comp .fst .snd
  have h : Sig x fun p : ℕ × ℕ => ∃ L, (chk G ((prefN x L, registerProgramAt p.1), 0) p.2).isSome = true := by
    refine sig_iff.2 ⟨fun p l => (chk G ((l, registerProgramAt p.1), 0) p.2).isSome, ?_, fun _ => Iff.rfl⟩
    exact (Primrec.option_isSome.comp ((primrec_chk hG).comp (Primrec.pair (Primrec.pair .snd
      (primrec_programAt.comp (Primrec.fst.comp .fst))) (.const 0)) (Primrec.snd.comp .fst))).to_comp
  refine h.existsNat.of_iff fun e => ?_
  constructor
  · rintro ⟨n, f, b, hb⟩
    obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 hb
    rw [Bridge.spec_natPrefix_eq] at hs
    obtain ⟨k, hk⟩ := (run_iff_chk G (prefN x n) _ 0 _).1 ⟨f, s, hs, rfl⟩
    exact ⟨k, n, by rw [hk]; rfl⟩
  · rintro ⟨k, n, h⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨f, s, hs, -⟩ := (run_iff_chk G (prefN x n) _ 0 _).2 ⟨k, hv⟩
    exact ⟨n, f, _, by rw [runOracleProgramFuel, Bridge.spec_natPrefix_eq]; exact Option.map_eq_some_iff.2 ⟨s, hs, rfl⟩⟩

#print axioms Machine6.sig_halts

/-- The initial segment of the oracle that a state contains. -/
def segOf (σ : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) σ.unpair.2).getD []

/-- It is primitive recursive. -/
theorem primrec_segOf : Primrec segOf :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)) (.const [])

#print axioms Machine6.primrec_segOf

/-- The loop that reads the oracle until the number e turns up in the jump. -/
def loopJ : Loop where
  init _ e := Nat.pair e (Encodable.encode ([] : List ℕ))
  act σ := if jumpB σ.unpair.1 (segOf σ) = true then 0 else 3
  idx _ := 0
  ora σ := (segOf σ).length
  step σ p := Nat.pair σ.unpair.1 (Encodable.encode (segOf σ ++ [p.2]))
  res _ := 0
  init_prim := Primrec₂.natPair.comp .snd (.const _)
  act_prim := .ite (Primrec.eq.comp (primrec_jumpB.comp (Primrec.fst.comp Primrec.unpair) primrec_segOf)
    (.const true)) (.const 0) (.const 3)
  idx_prim := .const 0
  ora_prim := Primrec.list_length.comp primrec_segOf
  step_prim := Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp .fst)) (Primrec.encode.comp
    (Primrec.list_append.comp (primrec_segOf.comp .fst) (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const []))))
  res_prim := .const 0

/-- The jump of the repository reduces to the set of the programs that halt. -/
theorem exists_jump_reduction : ∃ g : ℕ → ℕ, Computable g ∧ ∀ x e, e ∈ JumpSet x ↔ OracleProgramHalts x (g e) := by
  obtain ⟨fix, h⟩ := exists_prog_iff loopJ
  refine ⟨fun e => Encodable.encode (prog fix e), (Primrec.encode.comp (primrec_prog fix)).to_comp, fun x e => ?_⟩
  have ha : ∀ k, (loopJ.after x [] (loopJ.init 0 e) k).1 = Nat.pair e (Encodable.encode (prefN x k)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Loop.after, ih]
      rw [prefN_succ]
      simp [Loop.next, loopJ, segOf]
  have hact : ∀ k, loopJ.act (loopJ.after x [] (loopJ.init 0 e) k).1 = 0 ↔ jumpB e (prefN x k) = true := fun k => by
    rw [ha]
    simp [loopJ, segOf]
  rw [jumpB_iff, halts_iff, programAt_encode]
  constructor
  · intro hex
    classical
    obtain ⟨f, s, hs, -⟩ := (h x e [] 0 _ _).2 ⟨Nat.find hex, fun j hj h0 => Nat.find_min hex hj ((hact j).1 h0),
      (hact _).2 (Nat.find_spec hex), rfl, rfl⟩
    exact ⟨f, s, hs⟩
  · rintro ⟨f, s, hs⟩
    obtain ⟨k, -, h0, -⟩ := (h x e [] 0 _ _).1 ⟨f, s, hs, rfl, rfl⟩
    exact ⟨k, (hact k).1 h0⟩

#print axioms Machine6.exists_jump_reduction

/-- The two jumps are computable from each other. -/
theorem jump_equiv (x : NatBehaviour) : RecFn (OracleJump x) (Jf x) ∧ RecFn (Jf x) (OracleJump x) := by
  classical
  obtain ⟨g, hg, h1⟩ := exists_jump_reduction
  obtain ⟨f, hf, h2⟩ := Sig.toJump (sig_halts x)
  constructor
  · have : Jf x = fun i => OracleJump x (g i) := funext fun i => by
      simp only [Jf, OracleJump]; exact if_congr (h1 x i) rfl rfl
    rw [this]
    exact RecFn.comp ((recFn_iff_recIn _ _).2 (recIn_self _)) hg
  · have : OracleJump x = fun e => Jf x (f e) := funext fun e => by
      simp only [Jf, OracleJump]; exact if_congr (h2 e) rfl rfl
    rw [this]
    exact RecFn.comp ((recFn_iff_recIn _ _).2 (recIn_self _)) hf

#print axioms Machine6.jump_equiv

/-- High in the sense of the specification and of the repository is the same. -/
theorem highOracle_iff (x : NatBehaviour) : Part6.HighOracle x ↔ High x := by
  have h0 := jump_equiv EmptyOracle
  rw [Part6.HighOracle, Bridge3.oracleComputableFrom_iff]
  constructor
  · intro h
    exact PaperB.recFn_trans (jump_equiv x).2 (PaperB.recFn_trans (PaperB.recFn_trans h (jump_equiv _).1)
      (PaperB.jump_mono h0.1))
  · intro h
    exact PaperB.recFn_trans (jump_equiv x).1 (PaperB.recFn_trans (PaperB.recFn_trans h (PaperB.jump_mono h0.2))
      (jump_equiv _).2)

#print axioms Machine6.highOracle_iff

/-- “K is verifiable in the limit by a method computable from x exactly if x is high.” -/
theorem limit_K_iff (x : NatBehaviour) : RelVerifiesInLimit x K ↔ Part6.HighOracle x := by
  rw [highOracle_iff, Bridge3.relLimit_iff]
  exact K_effLimitVerifiableRel_iff x

#print axioms Machine6.limit_K_iff

/-- “The halting problem is an example.” -/
theorem high_halting : Part6.HighOracle (OracleJump EmptyOracle) :=
  (Bridge3.oracleComputableFrom_iff _ _).2 ((recFn_iff_recIn _ _).2 (recIn_self _))

#print axioms Machine6.high_halting

end Machine6
