module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Numbers.AbsBounds

/-! Written from corpus/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Exponential.ExpNearZero

theorem exp_near_zero (t : ℝ) (hH2 : abs t ≤ 1 / 2) :
    abs (Real.exp t - 1 - t) ≤ 2 * t ^ 2 := by
  set! u : ℝ := Real.exp t - 1 - t with hD1
  -- 1. thm:one-plus-at-most-exp x := t
  have s1 : 1 + t ≤ Real.exp t := by exact (Parley.Items.Stdlib.Logarithms.thm_one_plus_at_most_exp (x := t))
  -- 2. inequalities
  have s2 : Real.exp t - 1 - t ≥ 0 := by linarith only [s1]
  -- 3. substitute u = exp(t) − 1 − t (D1) into line 2
  have s3 : u ≥ 0 := Eq.subst (motive := (fun w : ℝ => w ≥ 0)) hD1.symm s2
  -- 4. thm:one-plus-at-most-exp x := −t
  have s4 : 1 + -t ≤ Real.exp (-t) := by exact (Parley.Items.Stdlib.Logarithms.thm_one_plus_at_most_exp (x := -t))
  -- 5. mun:exp-positive x := t
  have s5 : Real.exp t > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := t))
  -- 6. inequalities
  have s6 : Real.exp t ≥ 0 := by linarith only [s5]
  -- 7. calculation
  have s7 : (1 + -t) * Real.exp t ≤ 1 := by
    calc (1 + -t) * Real.exp t ≤ Real.exp (-t) * Real.exp t := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := 1 + -t) (y := Real.exp (-t)) (c := Real.exp t) s4 s6)
      _ = Real.exp (-t + t) := by
          have hI : Real.exp (-t + t) = Real.exp (-t) * Real.exp t := by exact_mod_cast ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := -(t : ℂ)) (b := (t : ℂ))))
          exact hI.symm
      _ = Real.exp (0 : ℝ) := by rw [show Real.exp (-t + t) = Real.exp (0 : ℝ) by ring_nf]
      _ = 1 := by
          have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
          linear_combination hv1
  -- 8. mun:abs-bounds x := t
  have s8 : t ≤ abs t := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := t)).1
  -- 9. transitivity, from H2, 8
  have s9 : t ≤ 1 / 2 := by exact le_trans s8 hH2
  -- 10. inequalities
  have s10 : 1 / 2 ≤ 1 + -t := by linarith only [s9]
  -- 11. mun:multiply-le-nonneg x := 1/2, y := 1 + −t, c := u, from 3, 10
  have s11 : 1 / 2 * u ≤ (1 + -t) * u := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := (1 / 2 : ℝ)) (y := 1 + -t) (c := u) s10 s3)
  -- 12. algebra, from D1
  have s12 : (1 + -t) * u = (1 + -t) * Real.exp t - 1 + t ^ 2 := by
    simp only [hD1] at ⊢
    ring1
  -- 13. inequalities
  have s13 : (1 + -t) * Real.exp t - 1 + t ^ 2 ≤ t ^ 2 := by linarith only [s7]
  -- 14. calculation
  have s14 : 1 / 2 * u ≤ t ^ 2 := by
    calc 1 / 2 * u ≤ (1 + -t) * u := s11
      _ = (1 + -t) * Real.exp t - 1 + t ^ 2 := s12
      _ ≤ t ^ 2 := s13
  -- 15. inequalities
  have s15 : u ≤ 2 * t ^ 2 := by linarith only [s14]
  -- 16. def:abs x := u, from 3
  have s16 : abs u = u := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := u)) s3
  -- 17. calculation
  calc abs (Real.exp t - 1 - t) = abs u := by simp (disch := omega) only [hD1]
    _ = u := s16
    _ ≤ 2 * t ^ 2 := s15

end Parley.Stdlib.Exponential.ExpNearZero
