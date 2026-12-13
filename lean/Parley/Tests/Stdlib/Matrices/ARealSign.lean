module

public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealSign

theorem a_real_sign (n : ℤ) (hH1 : 0 ≤ n) (σ : ↥((Set.Icc (1 : ℤ) n : Set ℤ)) → ℤ) (hH2 : σ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)) :
    True := by
  -- 1. mun:sign, from H2
  exact trivial

end Parley.Tests.Stdlib.Matrices.ARealSign
