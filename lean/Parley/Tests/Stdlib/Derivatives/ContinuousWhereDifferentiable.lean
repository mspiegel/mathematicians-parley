module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Parley.Stdlib.Derivatives.DifferentiableOnContinuous

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.ContinuousWhereDifferentiable

theorem continuous_where_differentiable (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH2 : Set.MapsTo u D (Set.univ : Set ℝ)) (hH3 : ∀ c ∈ D, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε))) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (u x - u c) < ε)))) := by
  -- 1. thm:differentiable-on-continuous f := u, from H1, H3
  exact (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := D) hH1 (f := u) (Set.mapsTo_univ _ _) hH3)

end Parley.Tests.Stdlib.Derivatives.ContinuousWhereDifferentiable
