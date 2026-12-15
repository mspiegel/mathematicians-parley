module

public import Matrices
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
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
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealMinorOfACombination

theorem a_real_minor_of_a_combination (n : ℤ) (hH1 : 0 < n) (c : ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (i : ℤ) (hH5 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH6 : j ∈ Finset.Icc (1 : ℤ) n) (hH7 : n ≥ 2) :
    LeanBridges.Matrices.minor (c • X - Y) i j = c • LeanBridges.Matrices.minor X i j - LeanBridges.Matrices.minor Y i j := by
  -- 1. mun:minor-of-a-combination, from H5, H6
  have r293_1 : n ≥ 2 := by exact hH7
  exact (Parley.Items.Stdlib.Matrices.mun_minor_of_a_combination (n := n) hH1 (c := c) (X := X) (Y := Y) (i := i) hH5 (j := j) hH6 r293_1)

end Parley.Tests.Stdlib.Matrices.ARealMinorOfACombination
