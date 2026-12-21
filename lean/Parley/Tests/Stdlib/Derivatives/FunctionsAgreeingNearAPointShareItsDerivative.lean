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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.DerivativeLocal

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.FunctionsAgreeingNearAPointShareItsDerivative

theorem functions_agreeing_near_a_point_share_its_derivative (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (B : Set ℝ) (hH2 : B ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH3 : Set.MapsTo u A (Set.univ : Set ℝ)) (v : ℝ → ℝ) (hH4 : Set.MapsTo v B (Set.univ : Set ℝ)) (t : ℝ) (p : ℝ) (ρ : ℝ) (hH8 : ρ > 0) (hH9 : (Set.Ioo (t - ρ) (t + ρ) : Set ℝ) ⊆ A ∩ B) (hH10 : ∀ x ∈ (Set.Ioo (t - ρ) (t + ρ) : Set ℝ), u x = v x) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - p) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ B) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((v x - v t) / (x - t) - p) < ε))) := by
  -- 1. thm:derivative-local D := A, E := B, f := u, g := v, c := t, L := p, r := ρ, from H1, H2, H3, H4, H8, H9, H10, H11
  exact (Parley.Stdlib.Derivatives.DerivativeLocal.derivative_local (D := A) hH1 (E := B) hH2 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (c := t) (L := p) (r := ρ) hH8 hH9 hH10 hH11)

end Parley.Tests.Stdlib.Derivatives.FunctionsAgreeingNearAPointShareItsDerivative
