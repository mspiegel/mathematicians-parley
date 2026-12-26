module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sequences

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitConstant

theorem limit_constant (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (c - c) < ε))) := by
  -- 1. algebra
  have s1 : c - c = 0 := by ring1
  -- 2. calculation
  have s2 : abs (c - c) = 0 := by
    calc abs (c - c) = abs 0 := congrArg (fun t : ℝ => abs t) s1
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 3. proof
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c - c) < ε)) := by
    intro ε
    intro hA1
    -- 3.1. proof
    have s3_1 : ∀ n : ℤ, 0 < n → n ≥ 1 → abs (c - c) < ε := by
      intro n hK2
      intro hA2
      -- 3.1.1. transitivity, from 2, A1
      exact Eq.trans_lt s2 hA1
    -- 3.2. exhibit, from 3.1
    exact ⟨(1 : ℤ), by norm_num, s3_1⟩
  -- 4. D1 x := (n ∈ ℕ ↦ c), L := c, from 3
  exact s3

end Parley.Stdlib.Sequences.LimitConstant
