module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Stdlib.Sums.FirstAndLast

/-! Written from tests/elaborator/a-row-applying-a-define-on-an-interval.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARowApplyingADefineOnAnInterval.AtANumeral

theorem at_a_numeral (a : ℝ) (h : ℝ) (n : ℤ) (hH3 : 0 < n) :
    a + 0 * h = a := by
  set! p : ℤ → ℝ := fun k : ℤ => a + (k : ℝ) * h with hD1
  -- 1. mun:first-and-last
  have s1a : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.FirstAndLast.first_and_last (n := n) hH3).1
  have s1b : n ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.FirstAndLast.first_and_last (n := n) hH3).2
  -- 2. calculation
  have r59_1 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact s1a
  have s2 : p 0 = a := by
    calc p 0 = a + 0 * h := by simp (disch := omega) only [hD1]; push_cast; norm_num
      _ = a := by ring1
  -- 3. calculation
  have r65_1 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := by exact s1a
  calc a + 0 * h = p 0 := by simp (disch := omega) only [hD1]; push_cast; norm_num
    _ = a := s2

end Parley.Tests.Elaborator.ARowApplyingADefineOnAnInterval.AtANumeral
