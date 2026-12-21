module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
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
public import Parley.Stdlib.Derivatives.DerivativeDifference

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.ADifferenceHasTheDifferenceOfDerivatives

theorem a_difference_has_the_difference_of_derivatives (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (B : Set ℝ) (hH2 : B ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH3 : Set.MapsTo u A (Set.univ : Set ℝ)) (v : ℝ → ℝ) (hH4 : Set.MapsTo v B (Set.univ : Set ℝ)) (t : ℝ) (p : ℝ) (q : ℝ) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - p) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ B) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((v x - v t) / (x - t) - q) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A ∩ B) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((u - v) x - (u - v) t) / (x - t) - (p - q)) < ε))) := by
  -- 1. thm:derivative-difference D := A, E := B, f := u, g := v, c := t, L := p, M := q, from H1, H2, H3, H4, H8, H9
  exact (Parley.Stdlib.Derivatives.DerivativeDifference.derivative_difference (D := A) hH1 (E := B) hH2 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (c := t) (L := p) (M := q) hH8 hH9)

end Parley.Tests.Stdlib.Derivatives.ADifferenceHasTheDifferenceOfDerivatives
