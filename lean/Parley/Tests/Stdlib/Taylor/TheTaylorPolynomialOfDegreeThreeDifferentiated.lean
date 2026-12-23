module

public import Counting
public import Reasoning
public import Batteries.Util.ExtendedBinder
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
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Taylor.TaylorPolynomialDerivative

/-! Written from tests/stdlib/taylor.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Taylor.TheTaylorPolynomialOfDegreeThreeDifferentiated

theorem the_taylor_polynomial_of_degree_three_differentiated (g : ℝ → ℝ) (b : ℝ) (hH3 : b ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g (Set.univ : Set ℝ) (2 + 1 : ℤ)).2) (R : ℝ → ℝ) (hH5 : R = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (2 + 1 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative g (Set.univ : Set ℝ) k).1 b / (LeanBridges.Counting.factorial k : ℝ) * (x - b) ^ k.toNat : ℝ))) (S : ℝ → ℝ) (hH7 : S = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (2 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} k).1 b / (LeanBridges.Counting.factorial k : ℝ) * (x - b) ^ k.toNat : ℝ))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs ((R x - R 1) / (x - 1) - S 1) < ε))) := by
  -- 1. thm:taylor-polynomial-derivative D := ℝ, f := g, n := 2, c := b, P := R, Q := S, from H3, H4, H5, H6, H7
  have r27_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have s1 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - S x) < ε)) := by exact (Parley.Stdlib.Taylor.TaylorPolynomialDerivative.taylor_polynomial_derivative (D := (Set.univ : Set ℝ)) r27_1 (f := g) (Set.mapsTo_univ _ _) (n := (2 : ℤ)) (by norm_num) (c := b) hH3 (P := R) hH5 (Q := S) hH7)
  -- 2. instantiate x := 1 in line 1
  exact (s1 (1 : ℝ))

end Parley.Tests.Stdlib.Taylor.TheTaylorPolynomialOfDegreeThreeDifferentiated
