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

namespace Parley.Tests.Stdlib.Matrices.ARealMatrixEntryOfACombination

theorem a_real_matrix_entry_of_a_combination (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (c : ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (i : ℤ) (hH6 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH7 : j ∈ Finset.Icc (1 : ℤ) m) :
    LeanBridges.Matrices.entry (c • X - Y) i j = c * LeanBridges.Matrices.entry X i j - LeanBridges.Matrices.entry Y i j := by
  -- 1. mun:matrix-entry-of-a-combination, from H6, H7
  exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_combination (n := n) hH1 (m := m) hH2 (c := c) (X := X) (Y := Y) (i := i) hH6 (j := j) hH7)

end Parley.Tests.Stdlib.Matrices.ARealMatrixEntryOfACombination
