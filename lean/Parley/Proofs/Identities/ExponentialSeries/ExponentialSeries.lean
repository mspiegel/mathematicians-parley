module

public import Counting
public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Parley.Items.Stdlib.Functions
public import Parley.Proofs.Identities.ExponentialSeries.LimitOfExponentialSums
public import Parley.Stdlib.Sequences.SeriesValueFromZero

/-! Written from proofs/identities/exponential-series.proof by parley build lean. -/

public section

namespace Parley.Proofs.Identities.ExponentialSeries.ExponentialSeries

theorem exponential_series (x : ℝ) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (0 : ℤ) b, (x ^ a.toNat / (LeanBridges.Counting.factorial a : ℝ) : ℝ)) - L) < ε))) = Real.exp x := by
  -- 1. thm:limit-of-exponential-sums
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) - Real.exp x) < ε)) := by exact (Parley.Proofs.Identities.ExponentialSeries.LimitOfExponentialSums.limit_of_exponential_sums (x := x))
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. thm:series-value-from-zero t := (k ∈ ℕ₀ ↦ xᵏ/k!), L := exp(x), from 1
  exact (Parley.Stdlib.Sequences.SeriesValueFromZero.series_value_from_zero (t := (fun k : ℤ => x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ))) (L := Real.exp x) s1)

end Parley.Proofs.Identities.ExponentialSeries.ExponentialSeries
