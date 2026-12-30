module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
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

namespace Parley.Stdlib.Trigonometry.CosAboveParabola

theorem cos_above_parabola (x : ℝ) (hH2 : 0 < abs x ∧ abs x < Real.pi) :
    1 - x ^ 2 / 2 < Real.cos x := by
  set! a : ℝ := abs x / 2 with hD1
  -- 1. inequalities
  have s1 : 0 < abs x / 2 := by linarith only [hH2.1]
  -- 2. inequalities
  have s2 : abs x / 2 < Real.pi / 2 := by linarith only [hH2.2]
  -- 3. substitute a = |x|/2 (D1) into line 1
  have s3 : 0 < a := Eq.subst (motive := (fun t : ℝ => 0 < t)) hD1.symm s1
  -- 4. substitute a = |x|/2 (D1) into line 2
  have s4 : a < Real.pi / 2 := Eq.subst (motive := (fun t : ℝ => t < Real.pi / 2)) hD1.symm s2
  -- 5. real arithmetic
  have s5 : Real.pi / 2 < Real.pi := by
    have hf1 : 3 < Real.pi := Real.pi_gt_three
    have hf2 : Real.pi < 4 := Real.pi_lt_four
    linarith only [hf1, hf2]
  -- 6. transitivity, from 4, 5
  have s6 : a < Real.pi := by exact lt_trans s4 s5
  -- 7. def:open-interval a := 0, b := π/2, x := a, from 3, 4
  have s7 : a ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := a) (a := (0 : ℝ)) (b := Real.pi / 2))).mpr ⟨⟨by trivial, s3⟩, s4⟩
  -- 8. def:open-interval a := 0, b := π, x := a, from 3, 6
  have s8 : a ∈ (Set.Ioo (0 : ℝ) Real.pi : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := a) (a := (0 : ℝ)) (b := Real.pi))).mpr ⟨⟨by trivial, s3⟩, s6⟩
  -- 9. thm:sin-below-angle, from 7
  have s9 : Real.sin a < a := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_1 (a := a) s7)
  -- 10. mun:sin-positive, from 8
  have s10 : 0 < Real.sin a := by exact (Parley.Items.Stdlib.Trigonometry.mun_sin_positive (a := a) s8)
  -- 11. mun:square-less x := sin(a), y := a, from 9
  have r102_1 : 0 ≤ Real.sin a := by linarith only [s10]
  have r102_2 : 0 ≤ a := by linarith only [s3]
  have s11 : Real.sin a ^ 2 < a ^ 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_square_less (x := Real.sin a) (y := a) r102_1 r102_2)).mp s9
  -- 12. mun:abs-square
  have s12 : abs x ^ 2 = x ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_abs_square (x := x))
  -- 13. calculation
  have s13 : a ^ 2 = x ^ 2 / 4 := by
    calc a ^ 2 = (abs x / 2) ^ 2 := by simp (disch := omega) only [hD1]
      _ = abs x ^ 2 / 4 := by ring1
      _ = x ^ 2 / 4 := congrArg (fun t : ℝ => t / 4) s12
  -- 14. algebra, from D1
  have s14 : a + a = abs x := by
    simp only [hD1] at ⊢
    ring1
  -- 15. mun:sin-cos-squares
  have s15 : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := by
    have hI : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_cos_squares (a := (a : ℂ))))
    exact hI
  -- 16. calculation
  have s16 : Real.cos x = 1 - 2 * Real.sin a ^ 2 := by
    calc Real.cos x = Real.cos (abs x) := by exact (Parley.Stdlib.Trigonometry.CosOfAbs.cos_of_abs (x := x)).symm
      _ = Real.cos (a + a) := congrArg (fun t : ℝ => Real.cos t) s14.symm
      _ = Real.cos a * Real.cos a - Real.sin a * Real.sin a := by
          have hI : Real.cos (a + a) = Real.cos a * Real.cos a - Real.sin a * Real.sin a := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.thm_cos_add (a := (a : ℂ)) (b := (a : ℂ))))
          exact hI
      _ = 1 - 2 * Real.sin a ^ 2 := by linear_combination s15
  -- 17. inequalities
  have s17 : 1 - 2 * a ^ 2 < 1 - 2 * Real.sin a ^ 2 := by linarith only [s11]
  -- 18. calculation
  calc 1 - x ^ 2 / 2 = 1 - 2 * (x ^ 2 / 4) := by ring1
    _ = 1 - 2 * a ^ 2 := congrArg (fun t : ℝ => 1 - 2 * t) s13.symm
    _ < 1 - 2 * Real.sin a ^ 2 := s17
    _ = Real.cos x := s16.symm

end Parley.Stdlib.Trigonometry.CosAboveParabola
