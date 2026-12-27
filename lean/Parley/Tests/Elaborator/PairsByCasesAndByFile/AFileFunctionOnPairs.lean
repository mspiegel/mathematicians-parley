module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/pairs-by-cases-and-by-file.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.PairsByCasesAndByFile.AFileFunctionOnPairs

theorem a_file_function_on_pairs :
    (5 * 2 - 3 * 1 : ℤ) = 7 := by
  -- 1. calculation
  calc (5 * 2 - 3 * 1 : ℤ) = 5 * 2 - 3 * 1 := rfl
    _ = 7 := by norm_num

end Parley.Tests.Elaborator.PairsByCasesAndByFile.AFileFunctionOnPairs
