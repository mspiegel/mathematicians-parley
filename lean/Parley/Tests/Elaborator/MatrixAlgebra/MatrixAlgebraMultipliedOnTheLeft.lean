module

public import Matrices
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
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

namespace Parley.Tests.Elaborator.MatrixAlgebra.MatrixAlgebraMultipliedOnTheLeft

theorem matrix_algebra_multiplied_on_the_left (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (t : ℝ) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (Z : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (hH7 : X = Z) :
    A * X - t • X = A * Z - t • Z := by
  -- 1. algebra, from H7
  linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ => (A - t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) * Y) hH7

end Parley.Tests.Elaborator.MatrixAlgebra.MatrixAlgebraMultipliedOnTheLeft
