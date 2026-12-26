module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Trigonometry

/-! Written from corpus/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Trigonometry.CosOfAbs

theorem cos_of_abs (x : ℝ) :
    Real.cos (abs x) = Real.cos x := by
  -- 1. mun:nonneg-or-neg
  have s1 : x ≥ 0 ∨ x < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := x))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. def:abs, from C1
    have s2_1 : abs x = x := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := x)) hC1
    -- 2.2. substitute |x| = x (line 2.1)
    exact congrArg (fun t : ℝ => Real.cos t) s2_1
  · skip
    -- 2.3. def:abs, from C2
    have s2_3 : abs x = -x := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := x)) hC2
    -- 2.4. calculation
    calc Real.cos (abs x) = Real.cos (-x) := congrArg (fun t : ℝ => Real.cos t) s2_3
      _ = Real.cos x := by
          have hI : Real.cos (-x) = Real.cos x := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_cos_negative (a := (x : ℂ))))
          exact hI

end Parley.Stdlib.Trigonometry.CosOfAbs
