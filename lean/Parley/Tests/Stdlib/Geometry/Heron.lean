module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Parley.Items.Stdlib.Geometry
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/stdlib/geometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Geometry.Heron

theorem heron (P : ℂ) (Q : ℂ) (R : ℂ) (s : ℝ) (hH5 : P ≠ R) (hH6 : Q ≠ R) (hH7 : s = (dist Q R + dist P R + dist P Q) / 2) :
    1 / 2 * (dist Q R * dist P R) * abs (Real.sin (Complex.arg ((P - R) / (Q - R)))) = Real.sqrt (s * (s - dist Q R) * ((s - dist P R) * (s - dist P Q))) := by
  -- 1. thm:geometry-triangle-inequality-points P := Q, Q := P
  have s1 : dist Q R ≤ dist Q P + dist P R := by exact (Parley.Items.Stdlib.Geometry.thm_triangle_inequality_points (P := Q) (Q := P) (R := R))
  -- 2. thm:geometry-triangle-inequality-points
  have s2 : dist P R ≤ dist P Q + dist Q R := by exact (Parley.Items.Stdlib.Geometry.thm_triangle_inequality_points (P := P) (Q := Q) (R := R))
  -- 3. thm:geometry-triangle-inequality-points Q := R, R := Q
  have s3 : dist P Q ≤ dist P R + dist R Q := by exact (Parley.Items.Stdlib.Geometry.thm_triangle_inequality_points (P := P) (Q := R) (R := Q))
  -- 4. inequalities
  have s4 : (dist Q R + dist P R + dist P Q) / 2 - dist Q R ≥ 0 := by
    rw [dist_comm Q P] at s1
    exact (by linarith only [s1])
  -- 5. substitute
  have s5 : s - dist Q R ≥ 0 := by
    have c1 : (dist Q R + dist P R + dist P Q) / 2 = s := congrArg (fun t : ℝ => t) hH7.symm
    have row1 : s - dist Q R ≥ 0 := Eq.subst (motive := (fun t : ℝ => t - dist Q R ≥ 0)) c1 s4
    exact row1
  -- 6. inequalities
  have s6 : (dist Q R + dist P R + dist P Q) / 2 - dist P R ≥ 0 := by linarith only [s2]
  -- 7. substitute
  have s7 : s - dist P R ≥ 0 := by
    have c1 : (dist Q R + dist P R + dist P Q) / 2 = s := congrArg (fun t : ℝ => t) hH7.symm
    have row1 : s - dist P R ≥ 0 := Eq.subst (motive := (fun t : ℝ => t - dist P R ≥ 0)) c1 s6
    exact row1
  -- 8. inequalities
  have s8 : (dist Q R + dist P R + dist P Q) / 2 - dist P Q ≥ 0 := by
    rw [dist_comm R Q] at s3
    exact (by linarith only [s3])
  -- 9. substitute
  have s9 : s - dist P Q ≥ 0 := by
    have c1 : (dist Q R + dist P R + dist P Q) / 2 = s := congrArg (fun t : ℝ => t) hH7.symm
    have row1 : s - dist P Q ≥ 0 := Eq.subst (motive := (fun t : ℝ => t - dist P Q ≥ 0)) c1 s8
    exact row1
  -- 10. inequalities, from 5, 7, 9
  have s10 : s - dist Q R + (s - dist P R) + (s - dist P Q) ≥ 0 := by linarith only [s5, s7, s9]
  -- 11. substitute
  have s11 : s ≥ 0 := by
    have c1 : s - dist Q R + (s - dist P R) + (s - dist P Q) = 3 * s - (dist Q R + dist P R + dist P Q) := by ring1
    have row1 : 3 * s - (dist Q R + dist P R + dist P Q) ≥ 0 := Eq.subst (motive := (fun t : ℝ => t ≥ 0)) c1 s10
    have c2 : s = (dist Q R + dist P R + dist P Q) / 2 := congrArg (fun t : ℝ => t) hH7
    have row2 : 3 * ((dist Q R + dist P R + dist P Q) / 2) - (dist Q R + dist P R + dist P Q) ≥ 0 := Eq.subst (motive := (fun t : ℝ => 3 * t - (dist Q R + dist P R + dist P Q) ≥ 0)) c2 row1
    have c3 : 3 * ((dist Q R + dist P R + dist P Q) / 2) - (dist Q R + dist P R + dist P Q) = (dist Q R + dist P R + dist P Q) / 2 := by ring1
    have row3 : (dist Q R + dist P R + dist P Q) / 2 ≥ 0 := Eq.subst (motive := (fun t : ℝ => t ≥ 0)) c3 row2
    have c4 : (dist Q R + dist P R + dist P Q) / 2 = s := congrArg (fun t : ℝ => t) hH7.symm
    have row4 : s ≥ 0 := Eq.subst (motive := (fun t : ℝ => t ≥ 0)) c4 row3
    exact row4
  -- 12. mun:product-nonneg x := s, y := s − |QR|, from 5, 11
  have s12 : s * (s - dist Q R) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := s) (y := s - dist Q R) s11 s5)
  -- 13. mun:product-nonneg x := s − |PR|, y := s − |PQ|, from 7, 9
  have s13 : (s - dist P R) * (s - dist P Q) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := s - dist P R) (y := s - dist P Q) s7 s9)
  -- 14. mun:product-nonneg x := s·(s − |QR|), y := (s − |PR|)·(s − |PQ|), from 12, 13
  have s14 : s * (s - dist Q R) * ((s - dist P R) * (s - dist P Q)) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := s * (s - dist Q R)) (y := (s - dist P R) * (s - dist P Q)) s12 s13)
  -- 15. thm:geometry-heron, from H5, H6, H7
  have r514_1 : s * (s - dist Q R) * ((s - dist P R) * (s - dist P Q)) ≥ 0 := by exact s14
  (have hyp := (Parley.Items.Stdlib.Geometry.thm_heron (P := P) (Q := Q) (R := R) (s := s) hH5 hH6 hH7); rw [show ((s : ℂ) * ((s : ℂ) - (dist Q R : ℂ)) * (((s : ℂ) - (dist P R : ℂ)) * ((s : ℂ) - (dist P Q : ℂ)))) ^ (1 / 2 : ℂ) = (Real.sqrt (s * (s - dist Q R) * ((s - dist P R) * (s - dist P Q))) : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_trans (by norm_num) s14)]; norm_num] at hyp; exact Complex.ofReal_injective (by push_cast at hyp ⊢; exact hyp))

end Parley.Tests.Stdlib.Geometry.Heron
