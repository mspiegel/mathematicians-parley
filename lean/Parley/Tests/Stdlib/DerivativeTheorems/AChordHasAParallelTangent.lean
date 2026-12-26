module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Stdlib.Derivatives.MeanValue

/-! Written from tests/stdlib/derivative-theorems.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.DerivativeTheorems.AChordHasAParallelTangent

theorem a_chord_has_a_parallel_tangent (p : ℝ) (q : ℝ) (hH3 : p < q) (u : ℝ → ℝ) (hH4 : Set.MapsTo u (Set.Icc p q : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc p q : Set ℝ) ⊆ (Set.Icc p q : Set ℝ) ∧ (∀ c ∈ (Set.Icc p q : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc p q : Set ℝ), abs (x - c) < δ → abs (u x - u c) < ε)))) (hH6 : ∀ c ∈ (Set.Ioo p q : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc p q : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε))) :
    (∃ t ∈ (Set.Ioo p q : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.Icc p q : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - (u q - u p) / (q - p)) < ε))) := by
  -- 1. inequalities
  have s1 : q - p ≠ 0 := ne_of_gt (by linarith only [hH3])
  -- 2. thm:mean-value a := p, b := q, f := u, from H3, H5, H6
  have r109_1 : q - p ≠ 0 := by exact s1
  exact (Parley.Stdlib.Derivatives.MeanValue.mean_value (a := p) (b := q) hH3 (f := u) (Set.mapsTo_univ _ _) hH5 hH6)

end Parley.Tests.Stdlib.DerivativeTheorems.AChordHasAParallelTangent
