module

public import Matrices
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-define-in-a-matrix-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineInAMatrixEquation.ANameInAnAssumptionAboutMatrices

theorem a_name_in_an_assumption_about_matrices (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hA1 : B * A = A * A) :
    B * A * A = A * A * A := by
  set! C : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ := A * A with hD1
  change B * A = C at hA1
  -- 1. algebra, from A1, D1
  simp only [hD1] at hA1
  push_cast at hA1
  linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ => Y * A) hA1

end Parley.Tests.Elaborator.ADefineInAMatrixEquation.ANameInAnAssumptionAboutMatrices
