module

public import Matrices
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.Field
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

namespace Parley.Tests.Elaborator.Vectors.AVectorLessItsProjection

theorem a_vector_less_its_projection (n : ℤ) (hH1 : 0 < n) (u : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (v : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (hH4 : LeanBridges.Matrices.entry (Matrix.transpose u * u) 1 1 ≠ 0) :
    LeanBridges.Matrices.entry (Matrix.transpose u * (v - (LeanBridges.Matrices.entry (Matrix.transpose u * v) 1 1 / LeanBridges.Matrices.entry (Matrix.transpose u * u) 1 1) • u)) 1 1 = 0 := by
  -- 1. algebra, from H4
  have hz1 : LeanBridges.Matrices.entry (Matrix.transpose u * u) 1 1 ≠ 0 := hH4
  linear_combination (norm := (matrix_normal; field))

end Parley.Tests.Elaborator.Vectors.AVectorLessItsProjection
