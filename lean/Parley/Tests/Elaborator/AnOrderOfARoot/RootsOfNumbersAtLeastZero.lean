module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Tests.Elaborator.AnOrderOfARoot.RootsSaidInOrder

/-! Written from tests/elaborator/an-order-of-a-root.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnOrderOfARoot.RootsOfNumbersAtLeastZero

theorem roots_of_numbers_at_least_zero (A : ℝ) (B : ℝ) (hH3 : 0 ≤ A) (hH4 : A < B) (hH5 : 0 ≤ B) :
    Real.sqrt A < Real.sqrt B := by
  -- 1. def:sqrt x := A, from H3
  have s1a : Real.sqrt A ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := A) hH3)
  have s1b : Real.sqrt A ^ 2 = A := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := A) hH3)
  -- 2. def:sqrt x := B, from H5
  have s2a : Real.sqrt B ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := B) hH5)
  have s2b : Real.sqrt B ^ 2 = B := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := B) hH5)
  -- 3. thm:roots-said-in-order, from H4, 1, 2
  exact (Parley.Tests.Elaborator.AnOrderOfARoot.RootsSaidInOrder.roots_said_in_order (A := A) (B := B) ⟨⟨by trivial, s1a⟩, s1b⟩ ⟨⟨by trivial, s2a⟩, s2b⟩ hH4 (le_trans (by norm_num) hH3) (le_trans (by norm_num) hH5))

end Parley.Tests.Elaborator.AnOrderOfARoot.RootsOfNumbersAtLeastZero
