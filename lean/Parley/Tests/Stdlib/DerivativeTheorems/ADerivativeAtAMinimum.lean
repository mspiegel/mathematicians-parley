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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.FermatMinimum

/-! Written from tests/stdlib/derivative-theorems.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.DerivativeTheorems.ADerivativeAtAMinimum

theorem a_derivative_at_a_minimum (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH2 : Set.MapsTo u A (Set.univ : Set ℝ)) (t : ℝ) (hH3 : t ∈ A) (M : ℝ) (hH5 : ∀ y ∈ A, abs (y - t) < 1 → u t ≤ u y) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - M) < ε))) :
    M = 0 := by
  -- 1. thm:fermat-minimum D := A, f := u, c := t, L := M, r := 1, from H1, H3, H5, H6
  exact (Parley.Stdlib.Derivatives.FermatMinimum.fermat_minimum (D := A) hH1 (f := u) (Set.mapsTo_univ _ _) (c := t) hH3 (L := M) (r := (1 : ℝ)) (by norm_num) hH5 hH6)

end Parley.Tests.Stdlib.DerivativeTheorems.ADerivativeAtAMinimum
