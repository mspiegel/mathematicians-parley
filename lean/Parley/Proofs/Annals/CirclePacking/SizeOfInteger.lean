module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.SizeOfInteger

lemma size_of_integer (a : ℤ) (hH2 : a ≠ 0) :
    (∃ n : ℤ, 0 < n ∧ (a = n ∨ a = -n)) := by
  -- 1. mun:integer-sign
  have s1 : 0 ≤ a ∨ 0 ≤ -a := by exact (Parley.Items.Stdlib.Numbers.mun_integer_sign (n := a))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. mun:nat0-nonzero, from C1, H2
    have s2_1 : 0 < a := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_nonzero (m := a) hC1 hH2)
    -- 2.2. algebra
    have s2_2 : a = a := by ring1
    -- 2.3. mun:or-left, from 2.2
    have s2_3 : a = a ∨ a = -a := by exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := a = a) (Q := a = -a) rfl)
    -- 2.4. exhibit, from 2.1, 2.3
    exact ⟨a, s2_1, s2_3⟩
  · skip
    -- 2.5. contradiction
    have s2_5 : -a ≠ 0 := by
      intro hS
      -- 2.5.1. algebra, from S
      have s2_5_1 : a = 0 := by linear_combination (-1) * hS
      exact hH2 s2_5_1
    have hD1_kind : 0 < -a := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_nonzero (m := -a) hC2 s2_5)
    set! n : ℤ := -a with hD1
    have hD1_pos := hD1_kind
    -- 2.6. algebra, from D1
    have s2_6 : a = -n := by
      simp only [hD1] at ⊢
      ring1
    -- 2.7. mun:or-right, from 2.6
    have s2_7 : a = n ∨ a = -n := by exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := a = n) (Q := a = -n) s2_6)
    -- 2.8. exhibit, from 2.7
    exact ⟨n, hD1_pos, s2_7⟩

end Parley.Proofs.Annals.CirclePacking.SizeOfInteger
