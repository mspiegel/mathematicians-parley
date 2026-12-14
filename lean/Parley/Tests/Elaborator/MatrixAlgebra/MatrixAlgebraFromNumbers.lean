module

public import Matrices
public import Mathlib.Algebra.Order.Module.Field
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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/matrix-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.MatrixAlgebra.MatrixAlgebraFromNumbers

theorem matrix_algebra_from_numbers (n : ℤ) (hH1 : 0 < n) (s : ℝ) (t : ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hH5 : s = t + 1) :
    s • X = t • X + X := by
  -- 1. algebra, from H5
  linear_combination (norm := matrix_expand) hH5 • X

end Parley.Tests.Elaborator.MatrixAlgebra.MatrixAlgebraFromNumbers
