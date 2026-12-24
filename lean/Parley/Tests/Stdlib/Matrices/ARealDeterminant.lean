module

public import Functions
public import Matrices
public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealDeterminant

theorem a_real_determinant (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.det A = (∑ᶠ σ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)), ((LeanBridges.Functions.sgn (Set.Icc (1 : ℤ) n : Set ℤ) σ : ℝ) * (∏ x ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A x (σ x) : ℝ)) : ℝ)) := by
  -- 1. def:determinant
  exact (Parley.Items.Stdlib.Matrices.def_determinant (n := n) hH1 (A := A))

end Parley.Tests.Stdlib.Matrices.ARealDeterminant
