module

public import Functions
public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.Set
public import Parley.Stdlib.Polynomials.ProductOfLinearFactors

/-! Written from tests/elaborator/a-define-of-matrix-entries.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineOfMatrixEntries.EntriesAPermutationTakes

theorem entries_a_permutation_takes (n : ℤ) (hH1 : 0 < n) (P : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (a : ℤ → ℤ) (hH3 : a ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)) :
    (∃ g : ℤ → ℝ, Set.MapsTo g (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, (∏ x ∈ Finset.Icc (1 : ℤ) n, (t * LeanBridges.Matrices.entry P x (a x) - LeanBridges.Matrices.entry P x (a x) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (g k * t ^ k.toNat : ℝ)))) := by
  set! p : ℤ → ℝ := fun x : ℤ => LeanBridges.Matrices.entry P x (a x) with hD1
  -- 1. thm:product-of-linear-factors
  have s1 : ∃ g : ℤ → ℝ, Set.MapsTo g (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, (∏ x ∈ Finset.Icc (1 : ℤ) n, (t * p x - p x : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (g k * t ^ k.toNat : ℝ))) := by exact (Parley.Stdlib.Polynomials.ProductOfLinearFactors.product_of_linear_factors (m := n) (le_of_lt hH1) (p := p) (q := p))
  -- 2. restate D1, 1
  exact s1

end Parley.Tests.Elaborator.ADefineOfMatrixEntries.EntriesAPermutationTakes
