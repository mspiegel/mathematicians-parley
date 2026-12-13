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

namespace Parley.Tests.Stdlib.Matrices.AnEntryOfATranspose

theorem an_entry_of_a_transpose (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (i : ℤ) (hH4 : i ∈ Finset.Icc (1 : ℤ) m) (j : ℤ) (hH5 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (Matrix.transpose A) i j = LeanBridges.Matrices.entry A j i := by
  -- 1. def:transpose-complex, from H4, H5
  exact (Parley.Items.Stdlib.Matrices.def_transpose_complex (n := n) hH1 (m := m) hH2 (A := A) (i := i) hH4 (j := j) hH5)

end Parley.Tests.Stdlib.Matrices.AnEntryOfATranspose
