import SpecLintCore

/-! Control file for the vacuity check: `spec-check.sh` expects errors here. `ok` and `okS` are the
only items that say something; every other definition is empty, every theorem is provable by `trivial` or
`simp`, or is listed wrongly under `deciding`. Not part of the library. -/

def A : Prop := True
def B (n : ℕ) : Prop := n = n
def C : Set ℕ := {n | n + 0 = n}
def D (_ : ℕ) : Set ℕ := ∅
def E' : Prop := B 3 ∧ C.Nonempty
structure F where
  a : ℕ
  h : a = a
def ok (n : ℕ) : Prop := n = 3
def okS : Set ℕ := {n | n = 3}
theorem t1 : ok 3 := by sorry
theorem t2 (n : ℕ) (h : n ∈ okS) : n ∈ okS := by sorry
theorem t3 : ∀ n, ok n → ¬ ok (n+1) := by sorry
theorem t4 (h : (1:ℕ) = 2) : ok 5 := by sorry
#vacuity_lint deciding t1 t3 t9
