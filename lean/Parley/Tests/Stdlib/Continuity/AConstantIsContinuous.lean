module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Stdlib.Continuity.ContinuousConstant

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.AConstantIsContinuous

theorem a_constant_is_continuous (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) :
    (A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs (((fun y : ℝ => 7) x : ℝ) - ((fun y : ℝ => 7) c : ℝ)) < ε)))) := by
  -- 1. thm:continuous-constant D := A, C := 7, from H1
  exact_mod_cast (Parley.Stdlib.Continuity.ContinuousConstant.continuous_constant (D := A) hH1 (C := (7 : ℝ)))

end Parley.Tests.Stdlib.Continuity.AConstantIsContinuous
