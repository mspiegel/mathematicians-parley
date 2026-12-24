module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Basel.PartialSumNearItsLimit
public import Parley.Stdlib.Sequences.LimitByABound
public import Parley.Stdlib.Sequences.LimitMultiple
public import Parley.Stdlib.Sequences.LimitOneOverN
public import Parley.Stdlib.Sequences.SeriesValue

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.Basel

theorem basel :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / (a : ℝ) ^ 2 : ℝ)) - L) < ε))) = Real.pi ^ 2 / 6 := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  have s3 : ∀ n : ℤ, 0 < n → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / (k : ℝ) ^ 2 : ℝ)) - Real.pi ^ 2 / 6) ≤ Real.pi ^ 2 * (1 / (n : ℝ)) := by
    intro n hK3
    -- 3.1. lem:partial-sum-near-its-limit m := n
    exact (Parley.Proofs.Wiedijk.Basel.PartialSumNearItsLimit.partial_sum_near_its_limit (m := n) hK3)
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. thm:limit-one-over-n
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - 0) < ε)) := by exact Parley.Stdlib.Sequences.LimitOneOverN.limit_one_over_n
  -- 7. thm:limit-multiple a := (n ∈ ℕ ↦ 1/n), c := π², L := 0, from 6
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (Real.pi ^ 2 * (1 / (a : ℝ)) - Real.pi ^ 2 * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => 1 / (n : ℝ))) (c := Real.pi ^ 2) (L := (0 : ℝ)) s6)
  -- 8. real arithmetic
  have s8 : Real.pi ^ 2 * 0 = 0 := by
    ring1
  -- 9. substitute π²·0 = 0 (line 8) into line 7
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (Real.pi ^ 2 * (1 / (a : ℝ)) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (Real.pi ^ 2 * (1 / (a : ℝ)) - t) < ε)))) s8 s7
  -- 10. thm:limit-by-a-bound a := (n ∈ ℕ ↦ Σ(k = 1 to n) 1/k²), e := (n ∈ ℕ ↦ π²·(1/n)), L := π²/6, from 3, 9
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (1 / (k : ℝ) ^ 2 : ℝ)) - Real.pi ^ 2 / 6) < ε)) := by exact (Parley.Stdlib.Sequences.LimitByABound.limit_by_a_bound (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / (k : ℝ) ^ 2 : ℝ))) (e := (fun n : ℤ => Real.pi ^ 2 * (1 / (n : ℝ)))) (L := Real.pi ^ 2 / 6) s3 s9)
  -- 11. thm:series-value t := (k ∈ ℕ ↦ 1/k²), L := π²/6, from 10
  exact (Parley.Stdlib.Sequences.SeriesValue.series_value (t := (fun k : ℤ => 1 / (k : ℝ) ^ 2)) (L := Real.pi ^ 2 / 6) s10)

end Parley.Proofs.Wiedijk.Basel.Basel
