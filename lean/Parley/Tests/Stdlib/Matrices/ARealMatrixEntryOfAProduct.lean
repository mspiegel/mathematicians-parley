module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealMatrixEntryOfAProduct

theorem a_real_matrix_entry_of_a_product (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (p : ℤ) (hH3 : 0 < p) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) p) ℝ) (i : ℤ) (hH6 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH7 : j ∈ Finset.Icc (1 : ℤ) p) :
    LeanBridges.Matrices.entry (A * B) i j = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k j : ℝ)) := by
  -- 1. mun:matrix-entry-of-a-product, from H6, H7
  exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_product (n := n) hH1 (m := m) hH2 (p := p) hH3 (A := A) (B := B) (i := i) hH6 (j := j) hH7)

end Parley.Tests.Stdlib.Matrices.ARealMatrixEntryOfAProduct
