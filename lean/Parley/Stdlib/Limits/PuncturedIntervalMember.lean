module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.PuncturedIntervalMember

theorem punctured_interval_member (x : ℝ) (a : ℝ) (δ : ℝ) (hH4 : 0 < abs (x - a) ∧ abs (x - a) < δ) :
    x ∈ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) := by
  -- 1. mun:abs-difference-lt c := a, from H4
  have s1 : a - δ < x ∧ x < a + δ := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := a) (δ := δ))).mp hH4.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := a) (δ := δ))).mp hH4.2).2⟩
  -- 2. def:open-interval a := a − δ, b := a + δ, from 1
  have s2 : x ∈ (Set.Ioo (a - δ) (a + δ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a - δ) (b := a + δ))).mpr ⟨⟨by trivial, s1.1⟩, s1.2⟩
  -- 3. mun:abs-positive x := x − a, from H4
  have s3 : x - a ≠ 0 := by
    have hI : x - a ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (a : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hH4.1))
    exact hI
  -- 4. algebra, from 3
  have s4 : x ≠ a := by intro hyp; exact s3 (by linear_combination hyp)
  -- 5. mun:remove-member Y := (a − δ, a + δ), u := x, from 2, 4
  exact ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo (a - δ) (a + δ) : Set ℝ)) (a := a) (u := x))).mpr ⟨s2, s4⟩

end Parley.Stdlib.Limits.PuncturedIntervalMember
