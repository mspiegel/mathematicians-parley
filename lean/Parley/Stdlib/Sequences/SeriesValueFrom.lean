module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sequences
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sequences.SequenceLimitUnique
public import Parley.Stdlib.Sequences.TermsFromAStart

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.SeriesValueFrom

theorem series_value_from (t : ℤ → ℝ) (m : ℤ) (hH2 : 0 ≤ m) (L : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - L) < ε))) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - L) < ε))) = L := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  have s2 : ∀ y : ℝ, (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - y) < ε))) → y = L := by
    intro y
    intro hA1
    -- 2.1. thm:sequence-limit-unique x := (n ∈ ℕ ↦ Σ(k = m to n) t(k)), A := y, B := L, from A1, H4
    exact (Parley.Stdlib.Sequences.SequenceLimitUnique.sequence_limit_unique (x := (fun n : ℤ => ∑ k ∈ Finset.Icc m n, (t k : ℝ))) (A := y) (B := L) hA1 hH4)
  -- 3. thm:the-one, from H4, 2
  have s3 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun y => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - y) < ε))) = L := by exact (Parley.Items.Stdlib.Reasoning.thm_the_one (P := (fun y : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - y) < ε)))) (v := L) hH4 s2)
  -- 4. D2
  have s4 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - L) < ε))) = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun y => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t k : ℝ)) - y) < ε))) := rfl
  -- 5. transitivity, from 3, 4
  exact (Eq.trans s3.symm s4.symm).symm

end Parley.Stdlib.Sequences.SeriesValueFrom
