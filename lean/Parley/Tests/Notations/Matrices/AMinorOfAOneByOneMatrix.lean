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
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/notations/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Matrices.AMinorOfAOneByOneMatrix

theorem a_minor_of_a_one_by_one_matrix (A : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) ℝ) (hH2 : Matrix.det (LeanBridges.Matrices.minor A 1 1) = 1) :
    Matrix.det (LeanBridges.Matrices.minor A 1 1) + 1 = 2 := by
  -- 1. algebra, from H2
  linear_combination hH2

end Parley.Tests.Notations.Matrices.AMinorOfAOneByOneMatrix
