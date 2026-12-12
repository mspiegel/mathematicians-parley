module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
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

/-! Written from tests/elaborator/rectangular-matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RectangularMatrices.ARectangularFunctionValue

theorem a_rectangular_function_value (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (hH3 : Set.MapsTo B (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ))) (M : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) m) ℂ) (k : ℤ) (hH5 : k ∈ Finset.Icc (0 : ℤ) n) :
    True := by
  -- 1. membership, from H3, H5
  exact trivial

end Parley.Tests.Elaborator.RectangularMatrices.ARectangularFunctionValue
