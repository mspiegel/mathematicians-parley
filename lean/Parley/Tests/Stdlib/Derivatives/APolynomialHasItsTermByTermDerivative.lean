module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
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
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.DerivativeFiniteSum

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.APolynomialHasItsTermByTermDerivative

theorem a_polynomial_has_its_term_by_term_derivative (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (b : ℤ → ℝ) (m : ℤ) (hH3 : 0 ≤ m) (u : ℝ → ℝ) (hH4 : Set.MapsTo u A (Set.univ : Set ℝ)) (t : ℝ) (ρ : ℝ) (hH7 : ρ > 0) (hH8 : (Set.Ioo (t - ρ) (t + ρ) : Set ℝ) ⊆ A) (hH9 : ∀ x ∈ A, u x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (b k * x ^ k.toNat : ℝ))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * b (k + 1) * t ^ k.toNat : ℝ))) < ε))) := by
  -- 1. thm:derivative-finite-sum D := A, a := b, n := m, h := u, c := t, r := ρ, from H1, H2, H4, H7, H8, H9
  exact (Parley.Stdlib.Derivatives.DerivativeFiniteSum.derivative_finite_sum (D := A) hH1 (a := b) (n := m) hH3 (h := u) (Set.mapsTo_univ _ _) (c := t) (r := ρ) hH7 hH8 hH9)

end Parley.Tests.Stdlib.Derivatives.APolynomialHasItsTermByTermDerivative
