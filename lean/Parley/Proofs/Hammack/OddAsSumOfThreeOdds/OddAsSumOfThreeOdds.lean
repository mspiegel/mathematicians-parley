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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/hammack/odd-as-sum-of-three-odds.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.OddAsSumOfThreeOdds.OddAsSumOfThreeOdds

theorem odd_as_sum_of_three_odds (n : ℤ) (hH2 : True ∧ ¬ (2 : ℤ) ∣ n) :
    (∃ a : ℤ, ∃ b : ℤ, ∃ c : ℤ, (((True ∧ ¬ (2 : ℤ) ∣ a) ∧ (True ∧ ¬ (2 : ℤ) ∣ b)) ∧ (True ∧ ¬ (2 : ℤ) ∣ c)) ∧ n = a + b + c) := by
  -- 1. arithmetic
  have s1 : (1 : ℤ) = 2 * 0 + 1 := by norm_num
  -- 2. mun:odd-form n := 1, from 1
  have s2 : True ∧ ¬ (2 : ℤ) ∣ (1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := (1 : ℤ)))).mpr ⟨(0 : ℤ), by norm_num⟩
  -- 3. arithmetic
  have s3 : (-1 : ℤ) = 2 * -1 + 1 := by norm_num
  -- 4. mun:odd-form n := −1, from 3
  have s4 : True ∧ ¬ (2 : ℤ) ∣ (-1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := (-1 : ℤ)))).mpr ⟨(-1 : ℤ), by norm_num⟩
  -- 5. algebra
  have s5 : n = n + 1 + -1 := by ring1
  -- 6. exhibit, from H2, 2, 4, 5
  exact ⟨n, (1 : ℤ), (-1 : ℤ), ⟨⟨⟨hH2, s2⟩, s4⟩, s5⟩⟩

end Parley.Proofs.Hammack.OddAsSumOfThreeOdds.OddAsSumOfThreeOdds
