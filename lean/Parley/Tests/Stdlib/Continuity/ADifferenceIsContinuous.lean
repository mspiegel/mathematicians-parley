module

public import Mathlib.Algebra.Notation.Pi.Defs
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
public import Parley.Stdlib.Continuity.ContinuousDifference

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ADifferenceIsContinuous

theorem a_difference_is_continuous (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH2 : Set.MapsTo u A (Set.univ : Set ℝ)) (v : ℝ → ℝ) (hH3 : Set.MapsTo v A (Set.univ : Set ℝ)) (hH4 : A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs (u x - u c) < ε)))) (hH5 : A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs (v x - v c) < ε)))) :
    (A ⊆ A ∩ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs ((u - v) x - (u - v) c) < ε)))) := by
  -- 1. thm:continuous-difference D := A, f := u, g := v, from H1, H4, H5
  exact (Parley.Stdlib.Continuity.ContinuousDifference.continuous_difference (D := A) hH1 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) hH4 hH5)

end Parley.Tests.Stdlib.Continuity.ADifferenceIsContinuous
