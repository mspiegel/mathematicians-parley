module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Parley.Stdlib.Continuity.ContinuousOnPart

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ContinuousOnASmallerSet

theorem continuous_on_a_smaller_set (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (B : Set ℝ) (hH2 : B ⊆ A) (u : ℝ → ℝ) (hH3 : Set.MapsTo u A (Set.univ : Set ℝ)) (hH4 : A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs (u x - u c) < ε)))) :
    (B ⊆ A ∧ (∀ c ∈ B, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ B, abs (x - c) < δ → abs (u x - u c) < ε)))) := by
  -- 1. thm:continuous-on-part D := A, E := B, f := u, from H1, H2, H4
  exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := A) hH1 (E := B) hH2 (f := u) (Set.mapsTo_univ _ _) hH4)

end Parley.Tests.Stdlib.Continuity.ContinuousOnASmallerSet
