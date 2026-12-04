module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Parley.Items.Stdlib.Geometry
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/euclid/midpoint-is-equidistant.proof by parley build lean. -/

public section

namespace Parley.Proofs.Euclid.MidpointIsEquidistant.MidpointIsEquidistant

theorem midpoint_is_equidistant (M : ℂ) (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (hH6 : M = Complex.mk ((a + c) / 2) ((b + d) / 2)) :
    dist (Complex.mk a b) M = dist M (Complex.mk c d) := by
  -- 1. mun:square-nonneg
  have s1 : (a - (a + c) / 2) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := a - (a + c) / 2))
  -- 2. mun:square-nonneg
  have s2 : (b - (b + d) / 2) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := b - (b + d) / 2))
  -- 3. inequalities, from 1, 2
  have s3 : (a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2 ≥ 0 := by linarith only [s1, s2]
  -- 4. mun:square-nonneg
  have s4 : ((a + c) / 2 - c) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := (a + c) / 2 - c))
  -- 5. mun:square-nonneg
  have s5 : ((b + d) / 2 - d) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := (b + d) / 2 - d))
  -- 6. inequalities, from 4, 5
  have s6 : ((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2 ≥ 0 := by linarith only [s4, s5]
  -- 7. mun:distance-by-coordinates
  have r36_1 : (a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2 ≥ 0 := by exact s3
  have s7 : dist (Complex.mk a b) (Complex.mk ((a + c) / 2) ((b + d) / 2)) = Real.sqrt ((a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2) := by exact (Parley.Items.Stdlib.Geometry.mun_distance_by_coordinates (a := a) (b := b) (c := (a + c) / 2) (d := (b + d) / 2))
  -- 8. substitute M = ((a + c)/2, (b + d)/2) (H6) into line 7
  have r40_1 : (a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2 ≥ 0 := by exact s3
  have s8 : dist (Complex.mk a b) M = Real.sqrt ((a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2) := Eq.subst (motive := (fun t : ℂ => dist (Complex.mk a b) t = Real.sqrt ((a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2))) hH6.symm s7
  -- 9. mun:distance-by-coordinates
  have r44_1 : ((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2 ≥ 0 := by exact s6
  have s9 : dist (Complex.mk ((a + c) / 2) ((b + d) / 2)) (Complex.mk c d) = Real.sqrt (((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2) := by exact (Parley.Items.Stdlib.Geometry.mun_distance_by_coordinates (a := (a + c) / 2) (b := (b + d) / 2) (c := c) (d := d))
  -- 10. substitute M = ((a + c)/2, (b + d)/2) (H6) into line 9
  have r48_1 : ((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2 ≥ 0 := by exact s6
  have s10 : dist M (Complex.mk c d) = Real.sqrt (((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2) := Eq.subst (motive := (fun t : ℂ => dist t (Complex.mk c d) = Real.sqrt (((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2))) hH6.symm s9
  -- 11. substitute
  have r52_1 : ((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2 ≥ 0 := by exact s6
  have s11 : dist (Complex.mk a b) M = Real.sqrt (((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2) := by
    have c1 : (a - (a + c) / 2) ^ 2 + (b - (b + d) / 2) ^ 2 = ((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2 := by ring1
    have row1 : dist (Complex.mk a b) M = Real.sqrt (((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2) := Eq.subst (motive := (fun t : ℝ => dist (Complex.mk a b) M = Real.sqrt t)) c1 s8
    exact row1
  -- 12. calculation
  calc dist (Complex.mk a b) M = Real.sqrt (((a + c) / 2 - c) ^ 2 + ((b + d) / 2 - d) ^ 2) := s11
    _ = dist M (Complex.mk c d) := s10.symm

end Parley.Proofs.Euclid.MidpointIsEquidistant.MidpointIsEquidistant
