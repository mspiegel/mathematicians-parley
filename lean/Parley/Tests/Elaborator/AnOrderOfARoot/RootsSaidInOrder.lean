module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/an-order-of-a-root.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnOrderOfARoot.RootsSaidInOrder

theorem roots_said_in_order (A : ℝ) (B : ℝ) (hH3 : (True ∧ Real.sqrt A ≥ 0) ∧ Real.sqrt A ^ 2 = A) (hH4 : (True ∧ Real.sqrt B ≥ 0) ∧ Real.sqrt B ^ 2 = B) (hH5 : A < B) (hA_nonneg : A ≥ 0) (hB_nonneg : B ≥ 0) :
    Real.sqrt A < Real.sqrt B := by
  -- 1. transitivity, from H3, H5, H4
  have s1 : Real.sqrt A ^ 2 < Real.sqrt B ^ 2 := by exact LT.lt.trans_eq (Eq.trans_lt hH3.2 hH5) hH4.2.symm
  -- 2. mun:square-less x := √A, y := √B, from 1
  have r18_3 : Real.sqrt A ≥ 0 := by exact hH3.1.2
  have r18_4 : Real.sqrt B ≥ 0 := by exact hH4.1.2
  exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := Real.sqrt A) (y := Real.sqrt B) r18_3 r18_4)).mpr s1

end Parley.Tests.Elaborator.AnOrderOfARoot.RootsSaidInOrder
