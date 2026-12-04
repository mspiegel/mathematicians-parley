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

/-! Written from proofs/setmm/root-order.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.RootOrder.RootOrder

theorem root_order (A : ℝ) (B : ℝ) (hH3 : 0 ≤ A) (hH4 : 0 ≤ B) :
    (A < B ↔ Real.sqrt A < Real.sqrt B) := by
  -- 1. def:sqrt x := A, from H3
  have s1a : Real.sqrt A ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := A) hH3)
  have s1b : Real.sqrt A ^ 2 = A := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := A) hH3)
  -- 2. def:sqrt x := B, from H4
  have s2a : Real.sqrt B ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := B) hH4)
  have s2b : Real.sqrt B ^ 2 = B := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := B) hH4)
  -- 3. both directions
  have r19_1 : 0 ≤ A := by exact hH3
  have r19_2 : 0 ≤ B := by exact hH4
  constructor
  · skip
    intro hD1
    -- 3.1. transitivity, from 1, D1, 2
    have r27_1 : 0 ≤ A := by exact hH3
    have r27_2 : 0 ≤ B := by exact hH4
    have s3_1 : Real.sqrt A ^ 2 < Real.sqrt B ^ 2 := by exact LT.lt.trans_eq (Eq.trans_lt s1b hD1) s2b.symm
    -- 3.2. mun:square-less x := √A, y := √B, from 3.1
    have r32_1 : 0 ≤ A := by exact hH3
    have r32_2 : 0 ≤ B := by exact hH4
    have r32_5 : Real.sqrt A ≥ 0 := by exact s1a
    have r32_6 : Real.sqrt B ≥ 0 := by exact s2a
    exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := Real.sqrt A) (y := Real.sqrt B) r32_5 r32_6)).mpr s3_1
  · skip
    intro hD2
    -- 3.3. mun:square-less x := √A, y := √B, from D2
    have r44_1 : 0 ≤ A := by exact hH3
    have r44_2 : 0 ≤ B := by exact hH4
    have r44_5 : Real.sqrt A ≥ 0 := by exact s1a
    have r44_6 : Real.sqrt B ≥ 0 := by exact s2a
    have s3_3 : Real.sqrt A ^ 2 < Real.sqrt B ^ 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := Real.sqrt A) (y := Real.sqrt B) r44_5 r44_6)).mp hD2
    -- 3.4. transitivity, from 1, 3.3, 2
    exact LT.lt.trans_eq (Eq.trans_lt s1b.symm s3_3) s2b

end Parley.Proofs.Setmm.RootOrder.RootOrder
