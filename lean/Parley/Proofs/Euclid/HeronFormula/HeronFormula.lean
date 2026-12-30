module

public import Geometry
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
public import Mathlib.Tactic.Set
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Parley.Items.Stdlib.Geometry
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/euclid/heron-formula.proof by parley build lean. -/

public section

namespace Parley.Proofs.Euclid.HeronFormula.HeronFormula

theorem heron_formula (A : ℂ) (B : ℂ) (C : ℂ) (hH4 : LeanBridges.Geometry.Triangle A B C) :
    1 / 2 * (dist B C * dist A C) * abs (Real.sin (Complex.arg ((A - C) / (B - C)))) = Real.sqrt ((dist B C + dist C A + dist A B) / 2 * ((dist B C + dist C A + dist A B) / 2 - dist B C) * ((dist B C + dist C A + dist A B) / 2 - dist C A) * ((dist B C + dist C A + dist A B) / 2 - dist A B)) := by
  set! s : ℝ := (dist B C + dist C A + dist A B) / 2 with hD1
  change 1 / 2 * (dist B C * dist A C) * abs (Real.sin (Complex.arg ((A - C) / (B - C)))) = Real.sqrt (s * (s - dist B C) * (s - dist C A) * (s - dist A B))
  -- 1. thm:triangle-inequality-points P := B, Q := A, R := C
  have s1 : dist B C ≤ dist B A + dist A C := by exact (Parley.Items.Stdlib.Geometry.thm_triangle_inequality_points (P := B) (Q := A) (R := C))
  -- 2. thm:triangle-inequality-points P := C, Q := B, R := A
  have s2 : dist C A ≤ dist C B + dist B A := by exact (Parley.Items.Stdlib.Geometry.thm_triangle_inequality_points (P := C) (Q := B) (R := A))
  -- 3. thm:triangle-inequality-points P := A, Q := C, R := B
  have s3 : dist A B ≤ dist A C + dist C B := by exact (Parley.Items.Stdlib.Geometry.thm_triangle_inequality_points (P := A) (Q := C) (R := B))
  -- 4. inequalities
  have s4 : (dist B C + dist C A + dist A B) / 2 - dist B C ≥ 0 := by
    rw [dist_comm B A] at s1
    rw [dist_comm C A] at hD1
    rw [dist_comm C A]
    exact (by linarith only [s1])
  -- 5. substitute
  have s5 : s - dist B C ≥ 0 := by
    have c1 : (dist B C + dist C A + dist A B) / 2 = s := congrArg (fun t : ℝ => t) hD1.symm
    have row1 : s - dist B C ≥ 0 := Eq.subst (motive := (fun t : ℝ => t - dist B C ≥ 0)) c1 s4
    exact row1
  -- 6. inequalities
  have s6 : (dist B C + dist C A + dist A B) / 2 - dist C A ≥ 0 := by
    rw [dist_comm C A, dist_comm C B, dist_comm B A] at s2
    rw [dist_comm C A] at hD1
    rw [dist_comm C A]
    exact (by linarith only [s2])
  -- 7. substitute
  have s7 : s - dist A C ≥ 0 := by
    have c1 : (dist B C + dist C A + dist A B) / 2 - dist C A = s - dist A C := by (have hyp := (by (have hyp := congrArg (fun t : ℝ => t - dist C A) hD1.symm; rw [dist_comm C A] at hyp ⊢; exact hyp) : (dist B C + dist C A + dist A B) / 2 - dist C A = s - dist A C); push_cast at hyp ⊢; exact_mod_cast hyp)
    have row1 : s - dist A C ≥ 0 := Eq.subst (motive := (fun t : ℝ => t ≥ 0)) c1 s6
    exact row1
  -- 8. inequalities
  have s8 : (dist B C + dist C A + dist A B) / 2 - dist A B ≥ 0 := by
    rw [dist_comm C B] at s3
    rw [dist_comm C A] at hD1
    rw [dist_comm C A]
    exact (by linarith only [s3])
  -- 9. substitute
  have s9 : s - dist A B ≥ 0 := by
    have c1 : (dist B C + dist C A + dist A B) / 2 = s := congrArg (fun t : ℝ => t) hD1.symm
    have row1 : s - dist A B ≥ 0 := Eq.subst (motive := (fun t : ℝ => t - dist A B ≥ 0)) c1 s8
    exact row1
  -- 10. membership, from D1
  -- 11. inequalities, from D1, 5, 7, 9
  have s11 : s ≥ 0 := by
    rw [dist_comm C A] at hD1
    exact (by linarith only [s5, s7, s9, hD1])
  -- 12. mun:product-nonneg x := s, y := s − |BC|, from 5, 10, 11
  have s12 : s * (s - dist B C) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := s) (y := s - dist B C) s11 s5)
  -- 13. mun:product-nonneg x := s − |AC|, y := s − |AB|, from 7, 9, 10
  have s13 : (s - dist A C) * (s - dist A B) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := s - dist A C) (y := s - dist A B) s7 s9)
  -- 14. mun:product-nonneg x := s·(s − |BC|), y := (s − |AC|)·(s − |AB|), from 10, 12, 13
  have s14 : s * (s - dist B C) * ((s - dist A C) * (s - dist A B)) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := s * (s - dist B C)) (y := (s - dist A C) * (s - dist A B)) s12 s13)
  -- 15. thm:heron P := A, Q := B, R := C, from D1, H4
  have r82_1 : s * (s - dist B C) * ((s - dist A C) * (s - dist A B)) ≥ 0 := by exact s14
  have s15 : 1 / 2 * (dist B C * dist A C) * abs (Real.sin (Complex.arg ((A - C) / (B - C)))) = Real.sqrt (s * (s - dist B C) * ((s - dist A C) * (s - dist A B))) := by (have hyp := (Parley.Items.Stdlib.Geometry.thm_heron (P := A) (Q := B) (R := C) (s := s) hH4.2.2.1 hH4.2.1 (by rw [hD1, dist_comm C A])); rw [show ((s : ℂ) * ((s : ℂ) - (dist B C : ℂ)) * (((s : ℂ) - (dist A C : ℂ)) * ((s : ℂ) - (dist A B : ℂ)))) ^ (1 / 2 : ℂ) = (Real.sqrt (s * (s - dist B C) * ((s - dist A C) * (s - dist A B))) : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_trans (by norm_num) s14)]; norm_num] at hyp; exact Complex.ofReal_injective (by push_cast at hyp ⊢; exact hyp))
  -- 16. algebra, from D1
  have s16 : s * (s - dist B C) * (s - dist C A) * (s - dist A B) = s * (s - dist B C) * ((s - dist A C) * (s - dist A B)) := by
    rw [dist_comm C A] at hD1
    rw [dist_comm C A]
    exact (by
      simp only [hD1] at ⊢
      ring1)
  -- 17. substitute
  have s17 : s * (s - dist B C) * (s - dist C A) * (s - dist A B) ≥ 0 := by
    have c1 : s * (s - dist B C) * ((s - dist A C) * (s - dist A B)) = s * (s - dist B C) * (s - dist C A) * (s - dist A B) := congrArg (fun t : ℝ => t) s16.symm
    have row1 : s * (s - dist B C) * (s - dist C A) * (s - dist A B) ≥ 0 := Eq.subst (motive := (fun t : ℝ => t ≥ 0)) c1 s14
    exact row1
  -- 18. substitute s·(s − |BC|)·(s − |CA|)·(s − |AB|) = s·(s − |BC|)·((s − |AC|)·(s − |AB|)) (line 16) into line 15
  have r94_1 : s * (s - dist B C) * (s - dist C A) * (s - dist A B) ≥ 0 := by exact s17
  exact Eq.subst (motive := (fun t : ℝ => 1 / 2 * (dist B C * dist A C) * abs (Real.sin (Complex.arg ((A - C) / (B - C)))) = Real.sqrt t)) s16.symm s15

end Parley.Proofs.Euclid.HeronFormula.HeronFormula
