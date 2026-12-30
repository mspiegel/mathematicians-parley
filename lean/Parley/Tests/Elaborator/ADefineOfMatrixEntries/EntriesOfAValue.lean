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
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-define-of-matrix-entries.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineOfMatrixEntries.EntriesOfAValue

theorem entries_of_a_value (n : ℤ) (hH1 : 0 < n) (d : ℤ) (hH2 : 0 ≤ d) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hH3 : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (i : ℤ) (hH4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (hH5 : j ∈ Finset.Icc (1 : ℤ) n) (k : ℤ) (hH6 : k ∈ Finset.Icc (0 : ℤ) d) :
    True := by
  set! p : ℤ → ℝ := fun m : ℤ => LeanBridges.Matrices.entry (X m) i j with hD1
  -- 1. mun:function-value f := p, from H6
  -- 2. substitute p(k) = X(k)(i, j) (D1) into line 1
  have r21_1 : k ∈ Finset.Icc (0 : ℤ) d := by exact hH6
  exact trivial

end Parley.Tests.Elaborator.ADefineOfMatrixEntries.EntriesOfAValue
