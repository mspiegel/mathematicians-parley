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
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/hammack/sum-even-same-parity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SumEvenSameParity.SumEvenSameParity

theorem sum_even_same_parity (x : ℤ) (y : ℤ) (hH3 : (2 : ℤ) ∣ x + y) :
    ((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y ∨ (True ∧ ¬ (2 : ℤ) ∣ x) ∧ True ∧ ¬ (2 : ℤ) ∣ y) := by
  -- 1. mun:even-or-odd n := x
  have s1 : (2 : ℤ) ∣ x ∨ True ∧ ¬ (2 : ℤ) ∣ x := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := x))
  -- 2. mun:even-or-odd n := y
  have s2 : (2 : ℤ) ∣ y ∨ True ∧ ¬ (2 : ℤ) ∣ y := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := y))
  -- 3. cases, from 1, 2
  rcases s1, s2 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    -- 3.1. join C1, C2
    have s3_1 : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := ⟨hC1, hC2⟩
    -- 3.2. mun:or-left P := x is even and y is even, Q := x is odd and y is odd, from 3.1
    exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) (Q := (True ∧ ¬ (2 : ℤ) ∣ x) ∧ True ∧ ¬ (2 : ℤ) ∣ y) s3_1)
  · skip
    rename_i hC3 hC4
    -- 3.3. obtain a: mun:even-form n := x, from C3
    obtain ⟨a, s3_3⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := x))).mp hC3
    -- 3.4. obtain b: mun:odd-form n := y, from C4
    obtain ⟨b, s3_4⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := y))).mp hC4
    -- 3.5. algebra, from 3.3, 3.4
    have s3_5 : x + y = 2 * (a + b) + 1 := by linear_combination s3_3 + s3_4
    -- 3.6. mun:odd-form n := x + y, from 3.5
    have s3_6 : True ∧ ¬ (2 : ℤ) ∣ x + y := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := x + y))).mpr ⟨a + b, s3_5⟩
    -- 3.7. mun:not-both n := x + y, from H3
    have s3_7 : ¬ (True ∧ ¬ (2 : ℤ) ∣ x + y) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := x + y) hH3)
    exact absurd s3_6 s3_7
  · skip
    rename_i hC5 hC6
    -- 3.8. obtain a: mun:odd-form n := x, from C5
    obtain ⟨a, s3_8⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := x))).mp hC5
    -- 3.9. obtain b: mun:even-form n := y, from C6
    obtain ⟨b, s3_9⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := y))).mp hC6
    -- 3.10. algebra, from 3.8, 3.9
    have s3_10 : x + y = 2 * (a + b) + 1 := by linear_combination s3_8 + s3_9
    -- 3.11. mun:odd-form n := x + y, from 3.10
    have s3_11 : True ∧ ¬ (2 : ℤ) ∣ x + y := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := x + y))).mpr ⟨a + b, s3_10⟩
    -- 3.12. mun:not-both n := x + y, from H3
    have s3_12 : ¬ (True ∧ ¬ (2 : ℤ) ∣ x + y) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := x + y) hH3)
    exact absurd s3_11 s3_12
  · skip
    rename_i hC7 hC8
    -- 3.13. join C7, C8
    have s3_13 : (True ∧ ¬ (2 : ℤ) ∣ x) ∧ True ∧ ¬ (2 : ℤ) ∣ y := ⟨hC7, hC8⟩
    -- 3.14. mun:or-right P := x is even and y is even, Q := x is odd and y is odd, from 3.13
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) (Q := (True ∧ ¬ (2 : ℤ) ∣ x) ∧ True ∧ ¬ (2 : ℤ) ∣ y) s3_13)

end Parley.Proofs.Hammack.SumEvenSameParity.SumEvenSameParity
