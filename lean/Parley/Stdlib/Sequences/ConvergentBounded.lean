module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Numbers.AbsBounds
public import Parley.Stdlib.Sequences.ConvergentAbsBounded

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.ConvergentBounded

theorem convergent_bounded (x : ℤ → ℝ) (L : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε))) :
    (∃ B : ℝ, ∀ m : ℤ, 0 < m → x m ≤ B) := by
  -- 1. obtain B: thm:convergent-abs-bounded, from H3
  obtain ⟨B, s1⟩ := (Parley.Stdlib.Sequences.ConvergentAbsBounded.convergent_abs_bounded (x := x) (L := L) hH3)
  -- 2. proof
  have s2 : ∀ m : ℤ, 0 < m → x m ≤ B := by
    intro m hK1
    -- 2.1. instantiate i := m in line 1
    have s2_1 : abs (x m) ≤ B := by exact (s1 m hK1)
    -- 2.2. mun:abs-bounds x := x(m)
    have s2_2 : x m ≤ abs (x m) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := x m)).1
    -- 2.3. transitivity, from 2.2, 2.1
    exact le_trans s2_2 s2_1
  -- 3. exhibit, from 2
  exact ⟨B, s2⟩

end Parley.Stdlib.Sequences.ConvergentBounded
