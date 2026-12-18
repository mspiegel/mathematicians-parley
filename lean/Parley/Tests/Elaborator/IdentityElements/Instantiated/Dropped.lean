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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/identity-elements/instantiated.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.Instantiated.Dropped

theorem dropped {γ : Type*} [Nonempty γ] (A : Set γ) (B : Set ℂ) (f : ℤ → ℂ) (hH3 : Set.MapsTo f (Set.univ : Set ℤ) B) (hH4 : ∀ k : ℤ, f k = f k * 1) (j : ℤ) (hH6 : ∃ m : ℝ, (m : ℂ) = f j) :
    f j = f j := by
  -- 1. instantiate k := j in H4
  have r10_1 : ∃ m : ℝ, (m : ℂ) = f j := by exact hH6
  simpa only [mul_one] using (hH4 j)

end Parley.Tests.Elaborator.IdentityElements.Instantiated.Dropped
