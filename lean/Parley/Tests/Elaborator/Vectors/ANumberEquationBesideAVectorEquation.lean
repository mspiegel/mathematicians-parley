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

/-! Written from tests/elaborator/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.Vectors.ANumberEquationBesideAVectorEquation

theorem a_number_equation_beside_a_vector_equation (n : ℤ) (hH1 : 0 < n) (c : ℝ) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (hH5 : x = y) (hH6 : c = 2) :
    LeanBridges.Matrices.entry (Matrix.transpose x * x) 1 1 + c = LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 + 2 := by
  -- 1. algebra, from H5, H6
  have hone2 : c • (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) ℝ) = (2 : ℝ) • (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) ℝ) := LeanBridges.Matrices.one_by_one_ext (by linear_combination (norm := one_by_one_expand) hH6)
  have hmat : Matrix.transpose x * x + c • (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) ℝ) = Matrix.transpose x * y + (2 : ℝ) • (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) ℝ) := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ => Matrix.transpose x * Y) hH5 + (1 : ℝ) • hone2
  linear_combination (norm := one_by_one_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) ℝ => LeanBridges.Matrices.entry Y 1 1) hmat

end Parley.Tests.Elaborator.Vectors.ANumberEquationBesideAVectorEquation
