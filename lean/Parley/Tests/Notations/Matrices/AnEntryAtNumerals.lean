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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/notations/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Matrices.AnEntryAtNumerals

theorem an_entry_at_numerals (A : Matrix (Finset.Icc (1 : ℤ) 2) (Finset.Icc (1 : ℤ) 3) ℝ) :
    LeanBridges.Matrices.entry A 1 2 + LeanBridges.Matrices.entry A 1 2 = 2 * LeanBridges.Matrices.entry A 1 2 := by
  -- 1. algebra
  ring1

end Parley.Tests.Notations.Matrices.AnEntryAtNumerals
