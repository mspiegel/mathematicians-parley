module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/recursion.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.Recursion.RuleNamesIndex

theorem rule_names_index (s : ℤ → ℤ) (hD1 : s 0 = (0 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → s (k + 1) = s k + k)) :
    (s 0 = 0 ∧ s (1 + 1) = s 1 + 1) := by
  -- 1. D1
  have s1 : s 0 = 0 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : s (1 + 1) = s 1 + 1 := by have hyp := hD1.2 (1 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 3. join 1, 2
  exact ⟨s1, s2⟩

end Parley.Tests.Elaborator.Recursion.RuleNamesIndex
