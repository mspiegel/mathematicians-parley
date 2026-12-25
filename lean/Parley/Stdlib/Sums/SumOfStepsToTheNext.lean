module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sums.SumOfStepsToTheNext

theorem sum_of_steps_to_the_next (m : ℤ) (hH1 : 0 ≤ m) (u : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k - u (k - 1) : ℝ)) = u (m + 1) - u 0 := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. def:range-between
  have r411_1 : 0 ≤ m + 1 := by linarith only [hH1]
  have r411_2 : m + 1 ≤ m + 1 := by linarith
  have s4 : m + 1 ∈ Finset.Icc (0 : ℤ) (m + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := m + 1) (a := (0 : ℤ)) (b := m + 1))).mpr ⟨r411_1, r411_2⟩
  -- 5. def:range-between
  have r416_1 : 0 ≤ m + 1 := by linarith only [hH1]
  have s5 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (m + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := (0 : ℤ)) (a := (0 : ℤ)) (b := m + 1))).mpr ⟨by norm_num, r416_1⟩
  -- 6. mun:sum-shift a := 0, b := m, c := 1, t := u, from 3
  have s6 : (∑ k ∈ Finset.Icc (0 : ℤ) m, (u k : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u (k - 1) : ℝ)) := by simpa only [zero_add, Int.cast_zero, Int.cast_one] using (Parley.Items.Stdlib.Sums.mun_sum_shift (t := u) (a := (0 : ℤ)) (b := m) (c := (1 : ℤ)))
  -- 7. mun:sum-last n := m, t := u
  have s7 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (u k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (u k : ℝ)) + u (m + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := u) (n := m) hH1)
  -- 8. mun:sum-first n := m + 1, t := u
  have s8 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (u k : ℝ)) = u 0 + (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k : ℝ)) := by simpa only [zero_add, Int.cast_zero, Int.cast_one] using (Parley.Items.Stdlib.Sums.mun_sum_first (t := u) (n := m + 1) (add_nonneg (hH1) (by norm_num)))
  -- 9. calculation
  calc (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k - u (k - 1) : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k : ℝ)) - (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u (k - 1) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_difference (t := u) (u := (fun k : ℤ => u (k - 1))) (a := (1 : ℤ)) (b := m + 1))
    _ = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k : ℝ)) - (∑ k ∈ Finset.Icc (0 : ℤ) m, (u k : ℝ)) := congrArg (fun t : ℝ => (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k : ℝ)) - t) s6.symm
    _ = u (m + 1) - u 0 := by linear_combination s7 + (-1) * s8

end Parley.Stdlib.Sums.SumOfStepsToTheNext
