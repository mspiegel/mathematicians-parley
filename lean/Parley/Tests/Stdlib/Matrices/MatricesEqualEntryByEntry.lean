module

public import Matrices
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.MatricesEqualEntryByEntry

theorem matrices_equal_entry_by_entry (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (hH5 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 m → LeanBridges.Matrices.entry X i j = LeanBridges.Matrices.entry Y i j)) :
    X = Y := by
  -- 1. mun:matrices-equal-by-entries-complex, from H5
  exact (Parley.Items.Stdlib.Matrices.mun_matrices_equal_by_entries_complex (n := n) hH1 (m := m) hH2 (X := X) (Y := Y) hH5)

end Parley.Tests.Stdlib.Matrices.MatricesEqualEntryByEntry
