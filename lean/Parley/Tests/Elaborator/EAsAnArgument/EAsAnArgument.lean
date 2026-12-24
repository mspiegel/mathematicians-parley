module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/e-as-an-argument.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EAsAnArgument.EAsAnArgument

theorem e_as_an_argument (g : ℝ → ℝ) :
    g (Real.exp 1) = 0 + g (Real.exp 1) := by
  -- 1. mun:function-value f := g, x := e, from H1
  -- 2. algebra, from 1
  refine (show g (Real.exp 1) = 0 + g (Real.exp 1) ↔ g (Real.exp 1) = g (Real.exp 1) by simp only [zero_add]).mpr ?_
  ring1

end Parley.Tests.Elaborator.EAsAnArgument.EAsAnArgument
