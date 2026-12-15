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

/-! Written from tests/notations/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Matrices.AMinorOfARectangularMatrix

theorem a_minor_of_a_rectangular_matrix (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) (n + 1)) (Finset.Icc (1 : ℤ) (m + 1)) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (i : ℤ) (hH5 : i ∈ Finset.Icc (1 : ℤ) (n + 1)) (j : ℤ) (hH6 : j ∈ Finset.Icc (1 : ℤ) (m + 1)) (hH7 : B = (LeanBridges.Matrices.resized (by ring) (by ring) (LeanBridges.Matrices.minor A i j) : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ)) :
    (LeanBridges.Matrices.resized (by ring) (by ring) (LeanBridges.Matrices.minor A i j) : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) = B := by
  have r192_1 : n + 1 ≥ 2 := by linarith only [hH1]
  have r192_2 : m + 1 ≥ 2 := by linarith only [hH2]
  -- 1. restate H7
  exact hH7.symm

end Parley.Tests.Notations.Matrices.AMinorOfARectangularMatrix
