module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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

/-! Written from tests/elaborator/identity-elements/substitute-row.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.SubstituteRow.Dropped

theorem dropped (x : ℝ) (y : ℝ) (hH3 : y = 3) (hH4 : x + 0 < y) :
    x < 3 := by
  -- 1. substitute
  have c1 : y = 3 := congrArg (fun t : ℝ => t) hH3
  have row1 : x < 3 := by (have hyp := Eq.subst (motive := (fun t : ℝ => x + 0 < t)) c1 hH4; push_cast [add_zero] at hyp ⊢; exact_mod_cast hyp)
  exact row1

end Parley.Tests.Elaborator.IdentityElements.SubstituteRow.Dropped
