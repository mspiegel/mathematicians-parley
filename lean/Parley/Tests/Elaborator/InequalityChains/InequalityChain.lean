module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/inequality-chains.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.InequalityChains.InequalityChain

theorem inequality_chain (x : ℝ) (y : ℝ) (hH3 : (0 < x ∧ x ≤ y) ∧ y < 1) :
    0 < y ∧ y < 1 := by
  -- 1. calculation
  have s1 : 0 < y := by
    calc (0 : ℝ) < x := hH3.1.1
      _ ≤ y := hH3.1.2
  -- 2. join 1, H3
  have s2 : 0 < y ∧ y < 1 := ⟨s1, hH3.2⟩
  exact ⟨(s2).1, (s2).2⟩

end Parley.Tests.Elaborator.InequalityChains.InequalityChain
