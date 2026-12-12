module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/rectangular-matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RectangularMatrices.AProductOfRectangularMatricesIsSquare

theorem a_product_of_rectangular_matrices_is_square (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (C : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) n) ℝ) :
    True := by
  -- 1. membership
  exact trivial

end Parley.Tests.Elaborator.RectangularMatrices.AProductOfRectangularMatricesIsSquare
