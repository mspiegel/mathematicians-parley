module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/matrix-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.MatrixMembership.AMinorAmongMatrices

theorem a_minor_among_matrices (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (i : ℤ) (hH4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH5 : j ∈ Finset.Icc (1 : ℤ) m) (hH6 : n ≥ 2) (hH7 : m ≥ 2) :
    True := by
  -- 1. mun:pos-int-nat
  have r81_1 : 0 < n - 1 := by linarith only [hH6]
  have s1 : 0 < n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := n - 1) r81_1)
  -- 2. mun:pos-int-nat
  have r85_1 : 0 < m - 1 := by linarith only [hH7]
  have s2 : 0 < m - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := m - 1) r85_1)
  -- 3. membership, from 1, 2
  have r89_1 : n ≥ 2 := by exact hH6
  have r89_2 : m ≥ 2 := by exact hH7
  exact trivial

end Parley.Tests.Elaborator.MatrixMembership.AMinorAmongMatrices
