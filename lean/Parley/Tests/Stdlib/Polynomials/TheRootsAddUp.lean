module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Parley.Stdlib.Polynomials.SumOfRoots

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.TheRootsAddUp

theorem the_roots_add_up (n : ℤ) (hH1 : 0 < n) (b : ℤ → ℝ) (s : ℤ → ℝ) (hH3 : Set.MapsTo s (Set.Icc (1 : ℤ) n : Set ℤ) (Set.univ : Set ℝ) ∧ Set.InjOn s (Set.Icc (1 : ℤ) n : Set ℤ)) (hH4 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → (∑ j ∈ Finset.Icc (0 : ℤ) n, (b j * s k ^ (n - j) : ℝ)) = 0) :
    b 0 * (∑ k ∈ Finset.Icc (1 : ℤ) n, (s k : ℝ)) = -b 1 := by
  -- 1. thm:sum-of-roots, from H2, H3, H4
  exact (Parley.Stdlib.Polynomials.SumOfRoots.sum_of_roots (m := n) hH1 (a := b) (r := s) hH3 hH4)

end Parley.Tests.Stdlib.Polynomials.TheRootsAddUp
