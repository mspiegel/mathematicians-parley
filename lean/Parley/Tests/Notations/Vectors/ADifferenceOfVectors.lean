module

public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/notations/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Vectors.ADifferenceOfVectors

theorem a_difference_of_vectors (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℂ) (y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℂ) (w : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℂ) (hH5 : w = x - y) :
    x - y = w := by
  -- 1. restate H5
  exact hH5.symm

end Parley.Tests.Notations.Vectors.ADifferenceOfVectors
