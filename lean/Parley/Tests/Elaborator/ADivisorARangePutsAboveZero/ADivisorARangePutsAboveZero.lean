module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-divisor-a-range-puts-above-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADivisorARangePutsAboveZero.ADivisorARangePutsAboveZero

theorem a_divisor_a_range_puts_above_zero (m : ℤ) (hH1 : 0 < m) (q : ℝ) (hH3 : q > 0) (k : ℤ) (hH4 : k ∈ Finset.Icc (1 : ℤ) m) :
    (3 * (m : ℝ) + 1) / ((k : ℝ) * q) = (3 * (m : ℝ) + 1) / q * (1 / (k : ℝ)) := by
  -- 1. algebra
  have r10_1 : q > 0 := by exact hH3
  have hz1 : (k : ℝ) ≠ 0 := (by exact_mod_cast (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH4).1).ne'); have hz2 : q ≠ 0 := r10_1.ne'; field

end Parley.Tests.Elaborator.ADivisorARangePutsAboveZero.ADivisorARangePutsAboveZero
