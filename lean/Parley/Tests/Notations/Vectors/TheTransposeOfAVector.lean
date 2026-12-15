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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/notations/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Vectors.TheTransposeOfAVector

theorem the_transpose_of_a_vector (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (R : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) n) ℝ) (hH4 : R = Matrix.transpose x) :
    Matrix.transpose x = R := by
  -- 1. restate H4
  exact hH4.symm

end Parley.Tests.Notations.Vectors.TheTransposeOfAVector
