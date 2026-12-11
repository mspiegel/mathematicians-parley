module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/matrix-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.MatrixMembership.AMatrixByCases

theorem a_matrix_by_cases (n : ℤ) (hH1 : 0 < n) (B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hH2 : Set.MapsTo B (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (F : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hD1 : ∀ k : ℤ, F k = @ite _ (k ∈ Finset.Icc (0 : ℤ) (n - 1)) (Classical.propDecidable (k ∈ Finset.Icc (0 : ℤ) (n - 1))) (B k) (0 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) (k : ℤ) :
    True := by
  -- 1. membership, from D1, H2
  exact trivial

end Parley.Tests.Elaborator.MatrixMembership.AMatrixByCases
