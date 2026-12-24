module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Proofs.Wiedijk.PrimeReciprocals.PrimeReciprocalsUnbounded
public import Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows
public import Parley.Stdlib.Sequences.ConvergentBounded

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.PrimeReciprocals

theorem prime_reciprocals :
    ¬ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) a : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - L) < ε))) := by
  -- the theorem. contradiction
  intro (hS1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) a : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - L) < ε)))
  -- 1. obtain L from S1
  obtain ⟨L, s1⟩ := hS1
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. mun:function-into E := R, from 2
  -- 4. obtain B: thm:convergent-bounded x := R, from 1, 3
  obtain ⟨B, s4⟩ := (Parley.Stdlib.Sequences.ConvergentBounded.convergent_bounded (x := (fun n : ℤ => ∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) (L := L) s1)
  -- 5. obtain N: thm:prime-reciprocals-unbounded M := B
  obtain ⟨N, s5a, s5b⟩ := (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimeReciprocalsUnbounded.prime_reciprocals_unbounded (M := B))
  -- 6. instantiate m := N in line 4
  have s6 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) N : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) ≤ B := by exact (s4 N s5a)
  -- 7. inequalities, from 6
  have s7 : ¬ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) N : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) > B := by linarith only [s6]
  exact s7 s5b

end Parley.Proofs.Wiedijk.PrimeReciprocals.PrimeReciprocals
