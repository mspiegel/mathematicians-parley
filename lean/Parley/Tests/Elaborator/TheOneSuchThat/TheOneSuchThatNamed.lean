module

public import Reasoning
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/elaborator/the-one-such-that.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TheOneSuchThat.TheOneSuchThatNamed

theorem the_one_such_that_named (v : ℝ) (hH2 : 2 * v = 6) (hH3 : ∀ y : ℝ, 2 * y = 6 → y = v) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun x => 2 * x = 6) = v := by
  -- 1. thm:the-one, from H2, H3
  exact (Parley.Items.Stdlib.Reasoning.thm_the_one (P := (fun x : ℝ => 2 * x = 6)) (v := v) hH2 hH3)

end Parley.Tests.Elaborator.TheOneSuchThat.TheOneSuchThatNamed
