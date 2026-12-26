module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/inequality-chains.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.InequalityChains.InequalityChainGoingDown

theorem inequality_chain_going_down (x : ℝ) (hH2 : x ≠ 0 ∧ 2 > x ∧ x ≥ 1) :
    ((x ≠ 0 ∧ 2 > x) ∧ x ≥ 1) := by
  -- 1. restate H2
  exact ⟨⟨hH2.1, hH2.2.1⟩, hH2.2.2⟩

end Parley.Tests.Elaborator.InequalityChains.InequalityChainGoingDown
