module

public import Matrices
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.AnEntryOfTheAdjugate

theorem an_entry_of_the_adjugate (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (i : ℤ) (hH3 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH4 : j ∈ Finset.Icc (1 : ℤ) n) (hH5 : n ≥ 2) :
    LeanBridges.Matrices.entry (Matrix.adjugate A) i j = (-1) ^ (i + j).toNat * Matrix.det (LeanBridges.Matrices.minor A j i) := by
  -- 1. def:adjugate, from H3, H4, H5
  exact (Parley.Items.Stdlib.Matrices.def_adjugate_2 (n := n) hH1 (A := A) (i := i) hH3 (j := j) hH4) hH5

end Parley.Tests.Stdlib.Matrices.AnEntryOfTheAdjugate
