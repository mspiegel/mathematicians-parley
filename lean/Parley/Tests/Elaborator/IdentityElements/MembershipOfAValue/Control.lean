module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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

/-! Written from tests/elaborator/identity-elements/membership-of-a-value.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.MembershipOfAValue.Control

theorem control (A : Set ℂ) (B : Set ℂ) (f : ℂ → ℂ) (hH3 : Set.MapsTo f A B) (j : ℤ) (hH5 : ∃ m : ℝ, (m : ℂ) = f (j : ℂ)) :
    (∃ m : ℝ, (m : ℂ) = f (j : ℂ) + 1) := by
  -- 1. membership, from H5
  (exact ⟨(Classical.choose hH5 : ℝ) + 1, by (push_cast; simp only [Classical.choose_spec hH5])⟩)

end Parley.Tests.Elaborator.IdentityElements.MembershipOfAValue.Control
