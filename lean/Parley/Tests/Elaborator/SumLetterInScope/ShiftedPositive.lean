module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/sum-letter-in-scope.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SumLetterInScope.ShiftedPositive

lemma shifted_positive (k : ℤ) (hH1 : 0 < k) (x : ℝ) (hH3 : x > 0) :
    (k : ℝ) + x > 0 := by
  -- 1. inequalities, from H1, H3
  linarith only [hH3, (show (k : ℝ) ≥ 1 by exact_mod_cast hH1)]

end Parley.Tests.Elaborator.SumLetterInScope.ShiftedPositive
