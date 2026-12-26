module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset

/-! Written from corpus/stdlib/sequences.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Sequences

theorem mun_first_terms_bounded (x : ℤ → ℝ) :
    ∀ K : ℤ, 0 < K → (∃ C : ℝ, ∀ m : ℤ, m ∈ Finset.Icc 1 K → abs (x m) ≤ C) :=
  fun K _ => ⟨∑ m ∈ Finset.Icc 1 (K : ℤ), |x m|, fun m hm => Finset.single_le_sum (f := fun m => |x m|) (fun i _ => abs_nonneg _) hm⟩

theorem def_sequence_limit (x : ℝ → ℝ) (L : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (n : ℝ) - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (n : ℝ) - L) < ε))) :=
  Iff.rfl

theorem def_series (t : ℝ → ℝ) (m : ℤ) (h1 : 0 ≤ m) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t (k : ℝ) : ℝ)) - L) < ε))) = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc m a, (t (k : ℝ) : ℝ)) - L) < ε))) :=
  by rfl

end Parley.Items.Stdlib.Sequences
