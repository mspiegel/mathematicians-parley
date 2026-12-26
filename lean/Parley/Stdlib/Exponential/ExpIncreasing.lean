module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Exponential.ExpIncreasing

theorem exp_increasing (a : ℝ) (b : ℝ) (hH3 : a ≤ b) :
    Real.exp a ≤ Real.exp b := by
  -- 1. thm:one-plus-at-most-exp x := b − a
  have s1 : 1 + (b - a) ≤ Real.exp (b - a) := by exact (Parley.Items.Stdlib.Logarithms.thm_one_plus_at_most_exp (x := b - a))
  -- 2. inequalities
  have s2 : 1 ≤ 1 + (b - a) := by linarith only [hH3]
  -- 3. transitivity, from 2, 1
  have s3 : 1 ≤ Real.exp (b - a) := by exact le_trans s2 s1
  -- 4. mun:exp-positive x := a
  have s4 : Real.exp a > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := a))
  -- 5. calculation
  calc Real.exp a = Real.exp a * 1 := by
        refine (show Real.exp a = Real.exp a * 1 ↔ Real.exp a = Real.exp a by simp only [mul_one]).mpr ?_
        ring1
    _ ≤ Real.exp a * Real.exp (b - a) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (1 : ℝ)) (y := Real.exp (b - a)) (c := Real.exp a) s3 s4)
    _ = Real.exp (a + (b - a)) := by
        have hI : Real.exp (a + (b - a)) = Real.exp a * Real.exp (b - a) := by exact_mod_cast ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (a : ℂ)) (b := (b : ℂ) - (a : ℂ))))
        exact hI.symm
    _ = Real.exp b := by rw [show Real.exp (a + (b - a)) = Real.exp b by ring_nf]

end Parley.Stdlib.Exponential.ExpIncreasing
