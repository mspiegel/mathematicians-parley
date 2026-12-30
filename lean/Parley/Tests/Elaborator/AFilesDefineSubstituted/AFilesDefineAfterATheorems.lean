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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-files-define-substituted.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFilesDefineSubstituted.AFilesDefineAfterATheorems

theorem a_files_define_after_a_theorems (k : ℤ) (hH1 : 0 < k) :
    1 + k + 1 = 1 + k + 1 := by
  set! b : ℤ := (1 : ℤ) with h_b
  set! c : ℤ := b + k with hD2
  -- 1. calculation
  calc c + 1 = b + k + 1 := congrArg (fun t : ℤ => t + 1) hD2
    _ = 1 + k + 1 := congrArg (fun t : ℤ => t + k + 1) h_b

end Parley.Tests.Elaborator.AFilesDefineSubstituted.AFilesDefineAfterATheorems
