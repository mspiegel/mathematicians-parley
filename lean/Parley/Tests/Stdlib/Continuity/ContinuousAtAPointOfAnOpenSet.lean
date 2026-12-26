module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Stdlib.Continuity.ContinuousAtFromOn

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ContinuousAtAPointOfAnOpenSet

theorem continuous_at_a_point_of_an_open_set (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH2 : Set.MapsTo u A (Set.univ : Set ℝ)) (V : Set ℝ) (hH3 : V ⊆ A) (hH4 : V ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ V, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ V)) (hH5 : V ⊆ A ∧ (∀ c ∈ V, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ V, abs (x - c) < δ → abs (u x - u c) < ε)))) (t : ℝ) (hH6 : t ∈ V) :
    (t ∈ A ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) \ ({t} : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (u x - u t) < ε)))) := by
  -- 1. thm:continuous-at-from-on D := A, f := u, U := V, c := t, from H1, H3, H4, H5, H6
  exact (Parley.Stdlib.Continuity.ContinuousAtFromOn.continuous_at_from_on (D := A) hH1 (f := u) (Set.mapsTo_univ _ _) (U := V) hH3 hH4 hH5 (c := t) hH6)

end Parley.Tests.Stdlib.Continuity.ContinuousAtAPointOfAnOpenSet
