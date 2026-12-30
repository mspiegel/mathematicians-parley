module

public import Matrices
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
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

/-! Written from tests/elaborator/vectors.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.Vectors.AVectorAndItsNegation

theorem a_vector_and_its_negation (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) :
    x + -x = (0 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) := by
  set! z : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ := (0 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) with hD1
  change x + -x = z
  -- 1. algebra, from D1
  simp only [hD1] at ⊢
  push_cast at ⊢
  linear_combination (norm := matrix_expand)

end Parley.Tests.Elaborator.Vectors.AVectorAndItsNegation
