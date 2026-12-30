module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-files-define-substituted.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFilesDefineSubstituted.AFilesDefinePutIn

theorem a_files_define_put_in :
    (1 + 3 : ℤ) = 1 + 3 := by
  set! b : ℤ := (1 : ℤ) with h_b
  -- 1. calculation
  exact congrArg (fun t : ℤ => t + 3) h_b

end Parley.Tests.Elaborator.AFilesDefineSubstituted.AFilesDefinePutIn
