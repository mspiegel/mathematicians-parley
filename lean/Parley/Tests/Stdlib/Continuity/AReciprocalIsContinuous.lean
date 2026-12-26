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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Continuity.ContinuousReciprocal

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.AReciprocalIsContinuous

theorem a_reciprocal_is_continuous (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH2 : Set.MapsTo u A (Set.univ : Set ℝ)) (w : ℝ → ℝ) (hH3 : Set.MapsTo w A (Set.univ : Set ℝ)) (hH4 : A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs (u x - u c) < ε)))) (hH5 : ∀ y ∈ A, u y ≠ 0) (hH6 : ∀ y ∈ A, w y = 1 / u y) :
    (A ⊆ A ∧ (∀ c ∈ A, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ A, abs (x - c) < δ → abs (w x - w c) < ε)))) := by
  -- 1. thm:continuous-reciprocal D := A, g := u, h := w, from H1, H4, H5, H6
  exact (Parley.Stdlib.Continuity.ContinuousReciprocal.continuous_reciprocal (D := A) hH1 (g := u) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) hH4 hH5 hH6)

end Parley.Tests.Stdlib.Continuity.AReciprocalIsContinuous
