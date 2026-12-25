module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Sums.SumOfStepsToTheNext

/-! Written from corpus/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sums.SumOfSteps

theorem sum_of_steps (n : ℤ) (hH1 : 0 < n) (u : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℤ) n, (u k - u (k - 1) : ℝ)) = u n - u 0 := by
  -- 1. mun:nat-minus-one
  have s1 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) hH1)
  -- 2. algebra
  have s2 : n = n - 1 + 1 := by ring1
  -- 3. exhibit, from 1, 2
  have s3 : ∃ m : ℤ, 0 ≤ m ∧ n = m + 1 := ⟨n - 1, s1, s2⟩
  -- 4. obtain m from line 3
  obtain ⟨m, s4a, s4b⟩ := s3
  -- 5. substitute n = m + 1 (line 4) into H2
  -- 6. thm:sum-of-steps-to-the-next, from 5
  have s6 : (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (u k - u (k - 1) : ℝ)) = u (m + 1) - u 0 := by exact (Parley.Stdlib.Sums.SumOfStepsToTheNext.sum_of_steps_to_the_next (m := m) s4a (u := u))
  -- 7. substitute n = m + 1 (line 4) into line 6
  exact Eq.subst (motive := (fun t : ℤ => (∑ k ∈ Finset.Icc (1 : ℤ) t, (u k - u (k - 1) : ℝ)) = u t - u 0)) s4b.symm s6

end Parley.Stdlib.Sums.SumOfSteps
