module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/setmm/arithmetic-geometric-mean.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.ArithmeticGeometricMean.ArithmeticGeometricMean

theorem arithmetic_geometric_mean (A : ℝ) (B : ℝ) (hH3 : A ≥ 0) (hH4 : B ≥ 0) :
    Real.sqrt (A * B) ≤ (A + B) / 2 := by
  -- 1. mun:product-nonneg x := A, y := B, from H3, H4
  have s1 : A * B ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := A) (y := B) hH3 hH4)
  -- 2. def:sqrt x := A·B, from 1
  have s2 : Real.sqrt (A * B) ^ 2 = A * B := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := A * B) s1)
  -- 3. def:sqrt x := A·B, from 1
  have s3 : Real.sqrt (A * B) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := A * B) s1)
  -- 4. inequalities, from H3, H4
  have s4 : A + B ≥ 0 := by linarith only [hH3, hH4]
  -- 5. inequalities
  have s5 : (A + B) / 2 ≥ 0 := by linarith only [s4]
  -- 6. algebra
  have s6 : ((A + B) / 2) ^ 2 = A * B + ((A - B) / 2) ^ 2 := by ring1
  -- 7. mun:square-nonneg x := (A − B)/2
  have s7 : ((A - B) / 2) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := (A - B) / 2))
  -- 8. inequalities
  have s8 : A * B ≤ A * B + ((A - B) / 2) ^ 2 := by linarith only [s7]
  -- 9. transitivity, from 2, 8, 6
  have r46_1 : A * B ≥ 0 := by exact s1
  have s9 : Real.sqrt (A * B) ^ 2 ≤ ((A + B) / 2) ^ 2 := by exact LE.le.trans_eq (Eq.trans_le s2 s8) s6.symm
  -- 10. mun:square-le x := √(A·B), y := (A + B)/2, from 3, 5, 9
  have r51_1 : A * B ≥ 0 := by exact s1
  exact ((Parley.Items.Stdlib.Numbers.mun_square_le (x := Real.sqrt (A * B)) (y := (A + B) / 2) s3 s5)).mpr s9

end Parley.Proofs.Setmm.ArithmeticGeometricMean.ArithmeticGeometricMean
