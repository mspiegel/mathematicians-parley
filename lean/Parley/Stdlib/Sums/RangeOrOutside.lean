module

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
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sums.RangeOrOutside

theorem range_or_outside (n : ℤ) (a : ℤ) (b : ℤ) :
    ((n < a ∨ n ∈ Finset.Icc a b) ∨ b < n) := by
  -- 1. mun:nonneg-or-neg x := n − a
  have s1 : n - a ≥ 0 ∨ n - a < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := n - a))
  -- 2. mun:nonneg-or-neg x := b − n
  have s2 : b - n ≥ 0 ∨ b - n < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := b - n))
  -- 3. cases, from 1
  rcases s1 with hC1 | hC4
  · skip
    -- 3.1. cases, from 2
    rcases s2 with hC2 | hC3
    · skip
      -- 3.1.1. inequalities
      have s3_1_1 : a ≤ n := by linarith only [hC1]
      -- 3.1.2. inequalities
      have s3_1_2 : n ≤ b := by linarith only [hC2]
      -- 3.1.3. def:range-between k := n, from 3.1.1, 3.1.2
      have s3_1_3 : n ∈ Finset.Icc a b := ((Parley.Items.Stdlib.Sums.def_range_between (k := n) (a := a) (b := b))).mpr ⟨s3_1_1, s3_1_2⟩
      -- 3.1.4. mun:or-right P := n < a, Q := n ∈ {a, …, b}, from 3.1.3
      have s3_1_4 : n < a ∨ n ∈ Finset.Icc a b := by exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := n < a) (Q := n ∈ Finset.Icc a b) s3_1_3)
      -- 3.1.5. mun:or-left P := n < a or n ∈ {a, …, b}, Q := b < n, from 3.1.4
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := n < a ∨ n ∈ Finset.Icc a b) (Q := b < n) s3_1_4)
    · skip
      -- 3.1.6. inequalities
      have s3_1_6 : b < n := by linarith only [hC3]
      -- 3.1.7. mun:or-right P := n < a or n ∈ {a, …, b}, Q := b < n, from 3.1.6
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := n < a ∨ n ∈ Finset.Icc a b) (Q := b < n) s3_1_6)
  · skip
    -- 3.2. inequalities
    have s3_2 : n < a := by linarith only [hC4]
    -- 3.3. mun:or-left P := n < a, Q := n ∈ {a, …, b}, from 3.2
    have s3_3 : n < a ∨ n ∈ Finset.Icc a b := by exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := n < a) (Q := n ∈ Finset.Icc a b) s3_2)
    -- 3.4. mun:or-left P := n < a or n ∈ {a, …, b}, Q := b < n, from 3.3
    exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := n < a ∨ n ∈ Finset.Icc a b) (Q := b < n) s3_3)

end Parley.Stdlib.Sums.RangeOrOutside
