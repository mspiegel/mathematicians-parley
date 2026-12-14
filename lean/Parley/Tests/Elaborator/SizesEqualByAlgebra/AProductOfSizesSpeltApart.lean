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
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/sizes-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SizesEqualByAlgebra.AProductOfSizesSpeltApart

theorem a_product_of_sizes_spelt_apart (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) (2 * n)) (Finset.Icc (1 : ℤ) (2 * n)) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) (n + n)) (Finset.Icc (1 : ℤ) (n + n)) ℝ) (hH4 : A * (LeanBridges.Matrices.resized (by ring) (by ring) B : Matrix (Finset.Icc (1 : ℤ) (2 * n)) (Finset.Icc (1 : ℤ) (n + n)) ℝ) = (LeanBridges.Matrices.resized (by ring) (by ring) B : Matrix (Finset.Icc (1 : ℤ) (2 * n)) (Finset.Icc (1 : ℤ) (n + n)) ℝ)) :
    A * (LeanBridges.Matrices.resized (by ring) (by ring) B : Matrix (Finset.Icc (1 : ℤ) (2 * n)) (Finset.Icc (1 : ℤ) (n + n)) ℝ) + (LeanBridges.Matrices.resized (by ring) (by ring) B : Matrix (Finset.Icc (1 : ℤ) (2 * n)) (Finset.Icc (1 : ℤ) (n + n)) ℝ) = (LeanBridges.Matrices.resized (by ring) (by ring) ((2 : ℝ) • B) : Matrix (Finset.Icc (1 : ℤ) (2 * n)) (Finset.Icc (1 : ℤ) (n + n)) ℝ) := by
  -- 1. algebra, from H4
  linear_combination (norm := matrix_expand) (1 : ℝ) • hH4

end Parley.Tests.Elaborator.SizesEqualByAlgebra.AProductOfSizesSpeltApart
