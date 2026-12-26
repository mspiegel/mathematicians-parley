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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.NeighboursProductEven

lemma neighbours_product_even (k : ℤ) :
    (∃ m : ℤ, k * (k - 1) = 2 * m) := by
  -- 1. mun:even-or-odd
  have s1 : (2 : ℤ) ∣ k ∨ True ∧ ¬ (2 : ℤ) ∣ k := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := k))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. obtain j: mun:even-form, from C1
    obtain ⟨j, s2_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := k))).mp hC1
    -- 2.2. algebra, from 2.1
    have s2_2 : k * (k - 1) = 2 * (j * (k - 1)) := by linear_combination (k - 1) * s2_1
    -- 2.3. exhibit, from 2.2
    exact ⟨j * (k - 1), s2_2⟩
  · skip
    -- 2.4. obtain j: mun:odd-form, from C2
    obtain ⟨j, s2_4⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := k))).mp hC2
    -- 2.5. algebra, from 2.4
    have s2_5 : k * (k - 1) = 2 * (k * j) := by linear_combination (k) * s2_4
    -- 2.6. exhibit, from 2.5
    exact ⟨k * j, s2_5⟩

end Parley.Proofs.Annals.TouchingCircles.NeighboursProductEven
