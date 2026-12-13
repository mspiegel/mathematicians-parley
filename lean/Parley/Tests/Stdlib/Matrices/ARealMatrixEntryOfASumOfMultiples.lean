module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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

namespace Parley.Tests.Stdlib.Matrices.ARealMatrixEntryOfASumOfMultiples

theorem a_real_matrix_entry_of_a_sum_of_multiples (n : ℤ) (hH1 : 0 < n) (a : ℤ) (b : ℤ) (c : ℤ → ℝ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hH5 : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (i : ℤ) (hH6 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH7 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (∑ k ∈ Finset.Icc a b, c k • X k) i j = (∑ k ∈ Finset.Icc a b, (c k * LeanBridges.Matrices.entry (X k) i j : ℝ)) := by
  -- 1. mun:matrix-entry-of-a-sum-of-multiples, from H6, H7
  exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum_of_multiples (c := c) (n := n) hH1 (a := a) (b := b) (X := X) (Set.mapsTo_univ _ _) (i := i) hH6 (j := j) hH7)

end Parley.Tests.Stdlib.Matrices.ARealMatrixEntryOfASumOfMultiples
