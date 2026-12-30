module

public import Counting
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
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
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Identities.ExponentialSeries.ExpNearItsPolynomial
public import Parley.Stdlib.Sequences.LimitByABound
public import Parley.Stdlib.Sequences.LimitMultiple
public import Parley.Stdlib.Sequences.LimitPowerOverFactorial
public import Parley.Stdlib.Sequences.LimitSubsequence

/-! Written from proofs/identities/exponential-series.proof by parley build lean. -/

public section

namespace Parley.Proofs.Identities.ExponentialSeries.LimitOfExponentialSums

theorem limit_of_exponential_sums (x : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) - Real.exp x) < ε))) := by
  set! B : ℝ := Real.exp (abs x + 1) with hD1
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. thm:limit-power-over-factorial x := |x|
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (abs x ^ a.toNat / (LeanBridges.Counting.factorial a : ℝ) - 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitPowerOverFactorial.limit_power_over_factorial (x := abs x))
  -- 5. proof
  have s5 : ∀ n : ℤ, 0 < n → 0 < n + 1 := by
    intro n hK1
    -- 5.1. membership
    exact add_pos (hK1) (by norm_num)
  -- 6. proof
  have s6 : ∀ n : ℤ, 0 < n → n ≤ n + 1 := by
    intro n hK1
    -- 6.1. inequalities
    linarith
  -- 7. thm:limit-subsequence x := (n ∈ ℕ ↦ |x|ⁿ/n!), s := (n ∈ ℕ ↦ n + 1), L := 0, from 4, 6
  have r354_2 : Set.MapsTo (fun n : ℤ => n + 1) {n : ℤ | 0 < n} {n : ℤ | 0 < n} := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun n : ℤ => n + 1)) (X := {n : ℤ | 0 < n}) (Y := {n : ℤ | 0 < n}) s5)
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (abs x ^ (a + 1).toNat / (LeanBridges.Counting.factorial (a + 1) : ℝ) - 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitSubsequence.limit_subsequence (x := (fun n : ℤ => abs x ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ))) (s := (fun n : ℤ => n + 1)) r354_2 (L := (0 : ℝ)) s6 s4)
  -- 8. thm:limit-multiple a := (n ∈ ℕ ↦ |x|ⁿ⁺¹/(n + 1)!), c := B, L := 0, from 7
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (B * (abs x ^ (a + 1).toNat / (LeanBridges.Counting.factorial (a + 1) : ℝ)) - B * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ))) (c := B) (L := (0 : ℝ)) s7)
  -- 9. substitute
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (B * (abs x ^ (a + 1).toNat / (LeanBridges.Counting.factorial (a + 1) : ℝ)) - 0) < ε)) := by
    have c1 : B * 0 = 0 := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (B * (abs x ^ (a + 1).toNat / (LeanBridges.Counting.factorial (a + 1) : ℝ)) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (B * (abs x ^ (a + 1).toNat / (LeanBridges.Counting.factorial (a + 1) : ℝ)) - t) < ε)))) c1 s8
    exact row1
  -- 10. proof
  -- what this block shows, Lean's types give
  -- 11. proof
  have s11 : ∀ n : ℤ, 0 < n → abs ((∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) - Real.exp x) ≤ B * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by
    intro n hK1
    -- 11.1. thm:exp-near-its-polynomial
    have s11_1 : abs (Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) ≤ Real.exp (abs x + 1) * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by exact (Parley.Proofs.Identities.ExponentialSeries.ExpNearItsPolynomial.exp_near_its_polynomial (x := x) (n := n) (le_of_lt hK1))
    -- 11.2. algebra
    have s11_2 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) - Real.exp x = -(Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) := by field
    -- 11.3. calculation
    calc abs ((∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) - Real.exp x) = abs (-(Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)))) := congrArg (fun t : ℝ => abs t) s11_2
      _ = abs (Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := Real.exp x - (∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))))
      _ ≤ Real.exp (abs x + 1) * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := s11_1
      _ = B * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)) := by simp (disch := omega) only [hD1]
  -- 12. thm:limit-by-a-bound a := (n ∈ ℕ ↦ Σ(k = 0 to n) xᵏ/k!), e := (n ∈ ℕ ↦ B·(|x|ⁿ⁺¹/(n + 1)!)), L := exp(x), from 9, 11
  exact (Parley.Stdlib.Sequences.LimitByABound.limit_by_a_bound (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (x ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) (e := (fun n : ℤ => B * (abs x ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ)))) (L := Real.exp x) s11 s9)

end Parley.Proofs.Identities.ExponentialSeries.LimitOfExponentialSums
