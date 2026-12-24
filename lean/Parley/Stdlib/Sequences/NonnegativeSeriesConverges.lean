module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sequences.MonotoneLimit

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.NonnegativeSeriesConverges

theorem nonnegative_series_converges (t : ℤ → ℝ) (hH2 : ∀ k : ℤ, 0 < k → t k ≥ 0) (B : ℝ) (hH4 : ∀ n : ℤ, 0 < n → (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) ≤ B) :
    (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (t k : ℝ)) - L) < ε))) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  have s2 : ∀ n : ℤ, 0 < n → (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) (n + 1), (t k : ℝ)) := by
    intro n hK1
    -- 2.1. mun:sum-extended a := 1, from H1
    have r2253_1 : n ≥ 1 := by linarith only [hK1]
    have s2_1 : (∑ k ∈ Finset.Icc (1 : ℤ) (n + 1), (t k : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) + t (n + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended (t := t) (a := (1 : ℤ)) (n := n) r2253_1)
    -- 2.2. instantiate k := n + 1 in H2
    have s2_2 : t (n + 1) ≥ 0 := by exact (hH2 (n + 1) (add_pos (hK1) (by norm_num)))
    -- 2.3. inequalities
    have s2_3 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) + t (n + 1) := by linarith only [s2_2]
    -- 2.4. substitute Σ(k = 1 to n + 1) t(k) = Σ(k = 1 to n) t(k) + t(n + 1) (line 2.1) into line 2.3
    exact Eq.subst (motive := (fun u : ℝ => (∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) ≤ u)) s2_1.symm s2_3
  -- 3. thm:monotone-limit x := (n ∈ ℕ ↦ Σ(k = 1 to n) t(k)), B := B, from H4, 2
  exact (Parley.Stdlib.Sequences.MonotoneLimit.monotone_limit (x := (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ))) s2 (B := B) hH4)

end Parley.Stdlib.Sequences.NonnegativeSeriesConverges
