module

public import Matrices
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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.Vectors.AVectorEquationIntoAProductOfTwoRowsTimesColumns

theorem a_vector_equation_into_a_product_of_two_rows_times_columns (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (z : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (hH5 : x = y) :
    LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 * LeanBridges.Matrices.entry (Matrix.transpose z * z) 1 1 = LeanBridges.Matrices.entry (Matrix.transpose y * y) 1 1 * LeanBridges.Matrices.entry (Matrix.transpose z * z) 1 1 := by
  -- 1. algebra, from H5
  have ht1 : LeanBridges.Matrices.entry (Matrix.transpose y * x) 1 1 = LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 := by rw [← LeanBridges.Matrices.entry_transpose_one (Matrix.transpose y * x)]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  linear_combination (norm := (matrix_normal; rw [ht1]; ring1)) (LeanBridges.Matrices.entry (Matrix.transpose z * z) 1 1 : ℝ) * congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ => LeanBridges.Matrices.entry (Matrix.transpose y * Y) 1 1) hH5

end Parley.Tests.Elaborator.Vectors.AVectorEquationIntoAProductOfTwoRowsTimesColumns
