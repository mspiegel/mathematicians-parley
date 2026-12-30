module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Stdlib.Trigonometry.CosOfAbs

/-! Written from corpus/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Trigonometry.SinOverAngle

theorem sin_over_angle (x : ℝ) (hH2 : 0 < abs x ∧ abs x < Real.pi / 2) :
    (Real.cos x < Real.sin x / x ∧ Real.sin x / x < 1) := by
  -- 1. mun:abs-positive, from H2
  have s1 : x ≠ 0 := by
    have hI : x ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hH2.1))
    exact hI
  set! a : ℝ := abs x with hD1
  -- 2. substitute a = |x| (D1) into H2
  have s2 : 0 < a ∧ a < Real.pi / 2 := Eq.subst (motive := (fun t : ℝ => 0 < t ∧ t < Real.pi / 2)) hD1.symm hH2
  -- 3. def:open-interval a := 0, b := π/2, x := a, from 2
  have s3 : a ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := a) (a := (0 : ℝ)) (b := Real.pi / 2))).mpr ⟨⟨by trivial, s2.1⟩, s2.2⟩
  -- 4. thm:sin-below-angle, from 3
  have s4a : Real.sin a < a := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_1 (a := a) s3)
  have s4b : a * Real.cos a < Real.sin a := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_2 (a := a) s3)
  -- 5. inequalities
  have s5 : a ≠ 0 := ne_of_gt (by linarith only [s2.1])
  -- 6. mun:nonneg-or-neg
  have s6 : x ≥ 0 ∨ x < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := x))
  -- 7. cases, from 6
  have s7 : Real.sin a / a = Real.sin x / x := by
    rcases s6 with hC1 | hC2
    · skip
      -- 7.1. def:abs, from C1
      have s7_1 : abs x = x := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := x)) hC1
      -- 7.2. transitivity, from D1, 7.1
      have s7_2 : a = x := by exact Eq.trans hD1 s7_1
      -- 7.3. substitute a = x (line 7.2)
      have r187_1 : a ≠ 0 := by exact s5
      have r187_2 : x ≠ 0 := by exact s1
      exact congrArg (fun t : ℝ => Real.sin t / t) s7_2
    · skip
      -- 7.4. def:abs, from C2
      have s7_4 : abs x = -x := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := x)) hC2
      -- 7.5. transitivity, from D1, 7.4
      have s7_5 : a = -x := by exact Eq.trans hD1 s7_4
      -- 7.6. mun:sin-negative a := x
      have s7_6 : Real.sin (-x) = -Real.sin x := by
        have hI : Real.sin (-x) = -Real.sin x := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_negative (a := (x : ℂ))))
        exact hI
      -- 7.7. calculation
      have r204_1 : a ≠ 0 := by exact s5
      have r204_2 : x ≠ 0 := by exact s1
      calc Real.sin a / a = Real.sin (-x) / -x := congrArg (fun t : ℝ => Real.sin t / t) s7_5
        _ = -Real.sin x / -x := congrArg (fun t : ℝ => t / -x) s7_6
        _ = Real.sin x / x := by have hz1 : x ≠ 0 := r204_2; field
  -- 8. algebra, from 5
  have s8 : a * (Real.sin a / a) = Real.sin a := by have hz1 : a ≠ 0 := s5; field
  -- 9. transitivity, from 4, 8
  have r215_1 : a ≠ 0 := by exact s5
  have s9 : a * Real.cos a < a * (Real.sin a / a) := by exact LT.lt.trans_eq s4b s8.symm
  -- 10. mun:less-scaled x := cos(a), y := sin(a)/a, c := a, from 2, 9
  have s10 : Real.cos a < Real.sin a / a := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := Real.cos a) (y := Real.sin a / a) (c := a) s2.1)).mpr s9
  -- 11. calculation
  have r222_1 : a ≠ 0 := by exact s5
  have s11 : a * (Real.sin a / a) < a * 1 := by
    calc a * (Real.sin a / a) = Real.sin a := s8
      _ < a := s4a
      _ = a * 1 := by
          refine (show a = a * 1 ↔ a = a by simp only [mul_one]).mpr ?_
          ring1
  -- 12. mun:less-scaled x := sin(a)/a, y := 1, c := a, from 2, 11
  have s12 : Real.sin a / a < 1 := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := Real.sin a / a) (y := (1 : ℝ)) (c := a) s2.1)).mpr s11
  -- 13. calculation
  have s13 : Real.cos a = Real.cos x := by
    calc Real.cos a = Real.cos (abs x) := by simp (disch := omega) only [hD1]
      _ = Real.cos x := by exact (Parley.Stdlib.Trigonometry.CosOfAbs.cos_of_abs (x := x))
  -- 14. substitute cos(a) = cos(x) (line 13) into line 10
  have r237_1 : a ≠ 0 := by exact s5
  have s14 : Real.cos x < Real.sin a / a := Eq.subst (motive := (fun t : ℝ => t < Real.sin a / a)) s13 s10
  -- 15. substitute sin(a)/a = sin(x)/x (line 7) into line 14
  have r241_1 : x ≠ 0 := by exact s1
  have s15 : Real.cos x < Real.sin x / x := Eq.subst (motive := (fun t : ℝ => Real.cos x < t)) s7 s14
  -- 16. substitute sin(a)/a = sin(x)/x (line 7) into line 12
  have r245_1 : x ≠ 0 := by exact s1
  have s16 : Real.sin x / x < 1 := Eq.subst (motive := (fun t : ℝ => t < 1)) s7 s12
  -- 17. join 15, 16
  exact ⟨s15, s16⟩

end Parley.Stdlib.Trigonometry.SinOverAngle
