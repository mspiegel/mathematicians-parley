module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/limit-define.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.LimitDefine

theorem def_limit (f : ℝ → ℝ) (D_f : Set ℝ) (L : ℝ) (a : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.LimitDefine
