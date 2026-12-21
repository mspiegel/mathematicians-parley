module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.DerivativePower

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.ACubeHasDerivativeThreeSquares

theorem a_cube_has_derivative_three_squares (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ D) (hH5 : ∀ x ∈ D, h x = x ^ 3) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - 3 * c ^ ((3 - 1) : ℤ).toNat) < ε))) := by
  -- 1. thm:derivative-power n := 3, r := 1, from H1, H2, H4, H5
  exact by intro ε h_2; exact_mod_cast (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := D) hH1 (h := h) (Set.mapsTo_univ _ _) (n := (3 : ℤ)) (by norm_num) (c := c) (r := (1 : ℝ)) (by norm_num) hH4 (by simpa only [Int.reduceToNat] using hH5)) ε h_2

end Parley.Tests.Stdlib.Derivatives.ACubeHasDerivativeThreeSquares
