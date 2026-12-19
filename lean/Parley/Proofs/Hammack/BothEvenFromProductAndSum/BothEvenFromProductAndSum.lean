module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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

/-! Written from proofs/hammack/both-even-from-product-and-sum.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.BothEvenFromProductAndSum.BothEvenFromProductAndSum

theorem both_even_from_product_and_sum (a : ℤ) (b : ℤ) (hH3 : (2 : ℤ) ∣ a * b) (hH4 : (2 : ℤ) ∣ a + b) :
    ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
  -- 1. mun:even-product-factor, from H3
  have s1 : (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b := by exact ((Parley.Items.Stdlib.Divisibility.mun_even_product_factor (a := a) (b := b))).mp hH3
  -- 2. obtain m: mun:even-form n := a + b, from H4
  obtain ⟨m, s2⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := a + b))).mp hH4
  -- 3. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 3.1. obtain j: mun:even-form, from C1
    obtain ⟨j, s3_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := a))).mp hC1
    -- 3.2. algebra, from 2, 3.1
    have s3_2 : b = 2 * (m - j) := by linear_combination s2 + (-1) * s3_1
    -- 3.3. mun:even-form n := b, from 3.2
    have s3_3 : (2 : ℤ) ∣ b := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := b))).mpr ⟨m - j, s3_2⟩
    -- 3.4. join C1, 3.3
    exact ⟨hC1, s3_3⟩
  · skip
    -- 3.5. obtain j: mun:even-form, from C2
    obtain ⟨j, s3_5⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := b))).mp hC2
    -- 3.6. algebra, from 2, 3.5
    have s3_6 : a = 2 * (m - j) := by linear_combination s2 + (-1) * s3_5
    -- 3.7. mun:even-form n := a, from 3.6
    have s3_7 : (2 : ℤ) ∣ a := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := a))).mpr ⟨m - j, s3_6⟩
    -- 3.8. join C2, 3.7
    exact ⟨s3_7, hC2⟩

end Parley.Proofs.Hammack.BothEvenFromProductAndSum.BothEvenFromProductAndSum
