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

/-! Written from tests/elaborator/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.Vectors.TwoVectorEquationsOneStepEach

theorem two_vector_equations_one_step_each (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (u : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (v : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (hH6 : x = y) (hH7 : u = v) :
    LeanBridges.Matrices.entry (Matrix.transpose x * x) 1 1 + LeanBridges.Matrices.entry (Matrix.transpose u * u) 1 1 = LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 + LeanBridges.Matrices.entry (Matrix.transpose u * v) 1 1 := by
  -- 1. algebra, from H6
  have s1 : LeanBridges.Matrices.entry (Matrix.transpose x * x) 1 1 = LeanBridges.Matrices.entry (Matrix.transpose x * y) 1 1 := by linear_combination (norm := one_by_one_expand) (1 : ℝ) * congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ => LeanBridges.Matrices.entry (Matrix.transpose x * Y) 1 1) hH6
  -- 2. algebra, from H7
  have s2 : LeanBridges.Matrices.entry (Matrix.transpose u * u) 1 1 = LeanBridges.Matrices.entry (Matrix.transpose u * v) 1 1 := by linear_combination (norm := one_by_one_expand) (1 : ℝ) * congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ => LeanBridges.Matrices.entry (Matrix.transpose u * Y) 1 1) hH7
  -- 3. algebra, from 1, 2
  linear_combination (norm := one_by_one_expand) (1 : ℝ) * s1 + (1 : ℝ) * s2

end Parley.Tests.Elaborator.Vectors.TwoVectorEquationsOneStepEach
