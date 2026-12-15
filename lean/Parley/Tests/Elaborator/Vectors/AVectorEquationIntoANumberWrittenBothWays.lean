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

namespace Parley.Tests.Elaborator.Vectors.AVectorEquationIntoANumberWrittenBothWays

theorem a_vector_equation_into_a_number_written_both_ways (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (hH4 : x = y) :
    LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 + LeanBridges.Matrices.entry (Matrix.transpose y * x) 1 1 = 2 * LeanBridges.Matrices.entry (Matrix.transpose y * y) 1 1 := by
  -- 1. algebra, from H4
  have ht1 : LeanBridges.Matrices.entry (Matrix.transpose y * x) 1 1 = LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 := by rw [← LeanBridges.Matrices.entry_transpose_one (Matrix.transpose y * x)]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  linear_combination (norm := (matrix_normal; rw [ht1]; ring1)) (2 : ℝ) * congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ => LeanBridges.Matrices.entry (Matrix.transpose y * Y) 1 1) hH4

end Parley.Tests.Elaborator.Vectors.AVectorEquationIntoANumberWrittenBothWays
