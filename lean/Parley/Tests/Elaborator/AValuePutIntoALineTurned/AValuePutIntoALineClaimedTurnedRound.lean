module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-value-put-into-a-line-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AValuePutIntoALineTurned.AValuePutIntoALineClaimedTurnedRound

theorem a_value_put_into_a_line_claimed_turned_round (F : ℤ) (G : ℤ) (r : ℝ) (hH4 : G = F) (hH5 : (G : ℝ) = r / 2) :
    (F : ℝ) = r / 2 := by
  -- 1. substitute G = r/2 (H5) into H4
  symm; have hH4_w : (G : ℝ) = (F : ℝ) := (by have hyp := congrArg (fun x : ℤ => (x : ℝ)) hH4; push_cast at hyp; linear_combination hyp); (have hyp := Eq.subst (motive := (fun t : ℝ => t = (F : ℝ))) hH5 hH4_w; push_cast at hyp ⊢; exact_mod_cast hyp)

end Parley.Tests.Elaborator.AValuePutIntoALineTurned.AValuePutIntoALineClaimedTurnedRound
