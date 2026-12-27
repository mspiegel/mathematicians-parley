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

namespace Parley.Stdlib.Limits.PuncturedIntervalDistance

theorem punctured_interval_distance (a : ℝ) (δ : ℝ) (x : ℝ) (hH3 : x ∈ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ)) :
    (0 < abs (x - a) ∧ abs (x - a) < δ) := by
  -- 1. mun:remove-member Y := (a − δ, a + δ), u := x, from H3
  have s1a : x ∈ (Set.Ioo (a - δ) (a + δ) : Set ℝ) := by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo (a - δ) (a + δ) : Set ℝ)) (a := a) (u := x))).mp hH3).1
  have s1b : x ≠ a := by
    have hI : x ≠ a := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo (a - δ) (a + δ) : Set ℝ)) (a := a) (u := x))).mp hH3).2)
    exact hI
  -- 2. def:open-interval a := a − δ, b := a + δ, from 1
  have s2 : a - δ < x ∧ x < a + δ := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a - δ) (b := a + δ))).mp s1a).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a - δ) (b := a + δ))).mp s1a).2⟩
  -- 3. mun:abs-difference-lt c := a, from 2
  have s3 : abs (x - a) < δ := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := a) (δ := δ))).mpr ⟨s2.1, s2.2⟩
  -- 4. algebra, from 1
  have s4 : x - a ≠ 0 := by intro hyp; exact s1b (by linear_combination hyp)
  -- 5. mun:abs-positive x := x − a, from 4
  have s5 : 0 < abs (x - a) := by
    have hI : abs (x - a) > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (a : ℂ)))).mp (by exact_mod_cast s4))
    exact hI
  -- 6. join 5, 3
  exact ⟨s5, s3⟩

end Parley.Stdlib.Limits.PuncturedIntervalDistance
