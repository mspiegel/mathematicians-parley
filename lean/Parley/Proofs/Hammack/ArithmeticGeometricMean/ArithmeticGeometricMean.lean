module

public import Batteries.Tactic.Init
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
public import Mathlib.Tactic.LinearCombination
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

/-! Written from proofs/hammack/arithmetic-geometric-mean.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ArithmeticGeometricMean.ArithmeticGeometricMean

theorem arithmetic_geometric_mean (a : ℝ) (b : ℝ) (hH3 : a > 0) (hH4 : b > 0) :
    a + b ≥ 2 * Real.sqrt (a * b) := by
  -- 1. inequalities
  have s1 : a ≥ 0 := by linarith only [hH3]
  -- 2. inequalities
  have s2 : b ≥ 0 := by linarith only [hH4]
  -- 3. mun:product-nonneg x := a, y := b, from 1, 2
  have s3 : a * b ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := a) (y := b) s1 s2)
  -- 4. def:sqrt x := a·b, from 3
  have s4a : Real.sqrt (a * b) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := a * b) s3)
  have s4b : Real.sqrt (a * b) ^ 2 = a * b := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := a * b) s3)
  -- 5. contradiction
  have r32_1 : a * b ≥ 0 := by exact s3
  by_contra hS
  -- 5.1. inequalities, from S, 4
  have r37_1 : a * b ≥ 0 := by exact s3
  have s5_1 : a + b < 2 * Real.sqrt (a * b) := by linarith only [hS]
  -- 5.2. inequalities
  have r41_1 : a * b ≥ 0 := by exact s3
  have s5_2 : 2 * Real.sqrt (a * b) ≥ 0 := by linarith only [s4a]
  -- 5.3. inequalities, from H3, H4
  have s5_3 : a + b > 0 := by linarith only [hH3, hH4]
  -- 5.4. inequalities
  have s5_4 : a + b ≥ 0 := by linarith only [s5_3]
  -- 5.5. mun:square-less x := a + b, y := 2·√(a·b), from 5.1, 5.2, 5.4
  have r55_1 : a * b ≥ 0 := by exact s3
  have s5_5 : (a + b) ^ 2 < (2 * Real.sqrt (a * b)) ^ 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := a + b) (y := 2 * Real.sqrt (a * b)) s5_4 s5_2)).mp s5_1
  -- 5.6. substitute
  have r60_1 : a * b ≥ 0 := by exact s3
  have s5_6 : (a + b) ^ 2 < 4 * (a * b) := by
    have c1 : (2 * Real.sqrt (a * b)) ^ 2 = 4 * (a * b) := by linear_combination (4) * s4b
    have row1 : (a + b) ^ 2 < 4 * (a * b) := Eq.subst (motive := (fun t : ℝ => (a + b) ^ 2 < t)) c1 s5_5
    exact row1
  -- 5.7. algebra
  have s5_7 : (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring1
  -- 5.8. mun:square-nonneg x := a − b
  have s5_8 : (a - b) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := a - b))
  -- 5.9. inequalities
  have s5_9 : (a + b) ^ 2 - 4 * (a * b) < 0 := by linarith only [s5_6]
  -- 5.10. transitivity, from 5.7, 5.9
  have s5_10 : (a - b) ^ 2 < 0 := by exact Eq.trans_lt s5_7 s5_9
  -- 5.11. inequalities, from 5.10
  have s5_11 : ¬ (a - b) ^ 2 ≥ 0 := by linarith only [s5_10]
  exact s5_11 s5_8

end Parley.Proofs.Hammack.ArithmeticGeometricMean.ArithmeticGeometricMean
