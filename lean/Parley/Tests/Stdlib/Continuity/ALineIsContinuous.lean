module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Continuity.ContinuousLinear

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ALineIsContinuous

theorem a_line_is_continuous (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) :
    (A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs ((fun y : ℝ => 2 * y + 3) x - (fun y : ℝ => 2 * y + 3) c) < ε)))) := by
  -- 1. thm:continuous-linear D := A, m := 2, b := 3, from H1
  exact (Parley.Stdlib.Continuity.ContinuousLinear.continuous_linear (D := A) hH1 (m := (2 : ℝ)) (b := (3 : ℝ)))

end Parley.Tests.Stdlib.Continuity.ALineIsContinuous
