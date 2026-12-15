module

public import Matrices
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
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/sizes-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SizesEqualByAlgebra.AMinorOneSizeSmaller

theorem a_minor_one_size_smaller (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) (n + 1)) (Finset.Icc (1 : ℤ) (n + 1)) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (i : ℤ) (hH4 : i ∈ Finset.Icc (1 : ℤ) (n + 1)) (hH5 : B = (LeanBridges.Matrices.resized (by ring) (by ring) (LeanBridges.Matrices.minor A i i) : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) :
    (LeanBridges.Matrices.resized (by ring) (by ring) (LeanBridges.Matrices.minor A i i) : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) = B := by
  have r8_1 : n + 1 ≥ 2 := by linarith only [hH1]
  -- 1. restate H5
  exact hH5.symm

end Parley.Tests.Elaborator.SizesEqualByAlgebra.AMinorOneSizeSmaller
