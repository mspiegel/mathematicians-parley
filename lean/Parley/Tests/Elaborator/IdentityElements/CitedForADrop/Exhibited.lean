module

public import Mathlib.Algebra.Group.Monoid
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

/-! Written from tests/elaborator/identity-elements/cited-for-a-drop.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.CitedForADrop.Exhibited

theorem exhibited (A : Set ℂ) (B : Set ℂ) (f : ℂ → ℂ) (hH3 : Set.MapsTo f A B) (j : ℤ) (z : ℝ) (hH6 : (z : ℂ) = 1 * f (j : ℂ)) (hH7 : ∃ m : ℝ, (m : ℂ) = f (j : ℂ)) :
    (∃ w : ℝ, (w : ℂ) = f (j : ℂ)) := by
  -- 1. exhibit, from H6, H7
  exact ⟨z, by simpa only [one_mul] using hH6⟩

end Parley.Tests.Elaborator.IdentityElements.CitedForADrop.Exhibited
