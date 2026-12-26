module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Harmonic.HarmonicUnbounded
public import Parley.Stdlib.Sequences.ConvergentBounded

/-! Written from proofs/wiedijk/harmonic.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Harmonic.Harmonic

theorem harmonic :
    ¬ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (1 / (k : ℝ) : ℝ)) - L) < ε))) := by
  -- the theorem. contradiction
  intro (hS : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (1 / (k : ℝ) : ℝ)) - L) < ε)))
  -- 1. obtain L from S
  obtain ⟨L, s1⟩ := hS
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. obtain B: thm:convergent-bounded, from 1
  obtain ⟨B, s3⟩ := (Parley.Stdlib.Sequences.ConvergentBounded.convergent_bounded (x := (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / (k : ℝ) : ℝ))) (L := L) s1)
  -- 4. obtain N: thm:harmonic-unbounded M := B
  obtain ⟨N, s4a, s4b⟩ := (Parley.Proofs.Wiedijk.Harmonic.HarmonicUnbounded.harmonic_unbounded (M := B))
  -- 5. instantiate m := N in line 3
  have s5 : (∑ k ∈ Finset.Icc (1 : ℤ) N, (1 / (k : ℝ) : ℝ)) ≤ B := by exact (s3 N s4a)
  -- 6. inequalities, from 5
  have s6 : ¬ (∑ k ∈ Finset.Icc (1 : ℤ) N, (1 / (k : ℝ) : ℝ)) > B := by linarith only [s5]
  exact s6 s4b

end Parley.Proofs.Wiedijk.Harmonic.Harmonic
