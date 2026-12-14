module

public import Matrices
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
public import Parley.Stdlib.Matrices.EntrywisePolynomial

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealEntrywisePolynomial

theorem a_real_entrywise_polynomial (n : ℤ) (hH1 : 0 < n) (d : ℤ) (hH2 : 0 ≤ d) (M : ℝ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hH3 : Set.MapsTo M (Set.univ : Set ℝ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (hH4 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 n → (∃ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, LeanBridges.Matrices.entry (M t) i j = (∑ k ∈ Finset.Icc (0 : ℤ) d, (c k * t ^ k.toNat : ℝ)))))) :
    (∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ, Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) ∧ (∀ t : ℝ, M t = (∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • B k))) := by
  -- 1. thm:entrywise-polynomial, from H4
  exact (Parley.Stdlib.Matrices.EntrywisePolynomial.entrywise_polynomial (n := n) hH1 (d := d) hH2 (M := M) (Set.mapsTo_univ _ _) hH4)

end Parley.Tests.Stdlib.Matrices.ARealEntrywisePolynomial
