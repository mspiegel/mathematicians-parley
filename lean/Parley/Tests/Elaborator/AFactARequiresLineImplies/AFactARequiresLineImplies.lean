module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-fact-a-requires-line-implies.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFactARequiresLineImplies.AFactARequiresLineImplies

theorem a_fact_a_requires_line_implies (m : ℤ) (hH1 : 0 < m) (n : ℤ) (hH2 : 0 < n) (w : ℝ) (hH4 : w ≥ 0) (hH5 : w ^ 2 = ((m : ℝ) * (n : ℝ)) ^ 2) :
    w = (m : ℝ) * (n : ℝ) := by
  -- 1. membership
  have s1 : 0 < m * n := mul_pos (hH1) (hH2)
  -- 2. mun:square-equal x := w, y := m·n, from H5
  have r17_1 : w ≥ 0 := by linarith only [hH4]
  have r17_2 : m * n ≥ 0 := by linarith only [s1]
  exact ((Parley.Items.Stdlib.Numbers.mun_square_equal (x := w) (y := (m : ℝ) * (n : ℝ)) r17_1 (by exact_mod_cast ge_iff_le.mp r17_2))).mp hH5

end Parley.Tests.Elaborator.AFactARequiresLineImplies.AFactARequiresLineImplies
