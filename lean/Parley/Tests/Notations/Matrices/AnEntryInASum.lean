module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/notations/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Matrices.AnEntryInASum

theorem an_entry_in_a_sum (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (x : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) 1) ℝ) (i : ℤ) (hH5 : i ∈ Finset.Icc (1 : ℤ) n) (hH6 : (∑ j ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i j * LeanBridges.Matrices.entry x j 1 : ℝ)) = 2) :
    (∑ j ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i j * LeanBridges.Matrices.entry x j 1 : ℝ)) + 1 = 3 := by
  -- 1. algebra, from H6
  linear_combination hH6

end Parley.Tests.Notations.Matrices.AnEntryInASum
