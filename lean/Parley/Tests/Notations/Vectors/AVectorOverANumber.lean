module

public import Matrices
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/notations/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Vectors.AVectorOverANumber

theorem a_vector_over_a_number (n : ℤ) (hH1 : 0 < n) (c : ℝ) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (w : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (hH5 : c ≠ 0) (hH6 : w = c⁻¹ • x) :
    c • w = x := by
  -- 1. algebra, from H5, H6
  have hz1 : c ≠ 0 := hH5
  linear_combination (norm := (matrix_normal; module_field)) (c : ℝ) • hH6

end Parley.Tests.Notations.Vectors.AVectorOverANumber
