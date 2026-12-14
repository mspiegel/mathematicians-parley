module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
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
public import Parley.Stdlib.Matrices.CoefficientsOfEqualMatrixPolynomials

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealCoefficientsOfEqualMatrixPolynomials

theorem a_real_coefficients_of_equal_matrix_polynomials (n : ℤ) (hH1 : 0 < n) (d : ℤ) (hH2 : 0 ≤ d) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hH3 : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hH4 : Set.MapsTo Y (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (hH5 : ∀ t : ℝ, (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • X m) = (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • Y m)) (k : ℤ) (hH6 : k ∈ Finset.Icc (0 : ℤ) d) :
    X k = Y k := by
  -- 1. thm:coefficients-of-equal-matrix-polynomials n := n, from H5, H6
  exact (Parley.Stdlib.Matrices.CoefficientsOfEqualMatrixPolynomials.coefficients_of_equal_matrix_polynomials (n := n) hH1 (d := d) hH2 (X := X) (Set.mapsTo_univ _ _) (Y := Y) (Set.mapsTo_univ _ _) hH5 (k := k) hH6)

end Parley.Tests.Stdlib.Matrices.ARealCoefficientsOfEqualMatrixPolynomials
