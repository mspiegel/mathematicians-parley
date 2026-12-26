module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/hammack/sum-of-squares-divisible-by-four.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SumOfSquaresDivisibleByFour.SumOfSquaresDivisibleByFour

theorem sum_of_squares_divisible_by_four (a : ℤ) (b : ℤ) (hH3 : (4 : ℤ) ∣ a ^ 2 + b ^ 2) :
    ¬ ((True ∧ ¬ (2 : ℤ) ∣ a) ∧ True ∧ ¬ (2 : ℤ) ∣ b) := by
  -- 1. obtain k: def:divides, from H3
  obtain ⟨k, s1⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := a ^ 2 + b ^ 2))).mp hH3
  -- 2. contradiction
  intro hS
  -- 2.1. obtain m: mun:odd-form n := a, from S
  obtain ⟨m, s2_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := a))).mp hS.1
  -- 2.2. obtain n: mun:odd-form n := b, from S
  obtain ⟨n, s2_2⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := b))).mp hS.2
  -- 2.3. substitute a = 2m + 1 (line 2.1)
  have s2_3 : a ^ 2 = (2 * m + 1) ^ 2 := congrArg (fun t : ℤ => t ^ 2) s2_1
  -- 2.4. substitute b = 2n + 1 (line 2.2)
  have s2_4 : b ^ 2 = (2 * n + 1) ^ 2 := congrArg (fun t : ℤ => t ^ 2) s2_2
  -- 2.5. algebra, from 1, 2.3, 2.4
  have s2_5 : (2 * m + 1) ^ 2 + (2 * n + 1) ^ 2 = 4 * k := by linear_combination s1 + (-1) * s2_3 + (-1) * s2_4
  -- 2.6. algebra, from 2.5
  have s2_6 : 1 = 2 * (k - m ^ 2 - m - n ^ 2 - n) := by qify at *; linear_combination ((1 / 2 : ℚ)) * s2_5
  -- 2.7. mun:even-form n := 1, from 2.6
  have s2_7 : (2 : ℤ) ∣ (1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := (1 : ℤ)))).mpr ⟨k - m ^ 2 - m - n ^ 2 - n, s2_6⟩
  -- 2.8. mun:not-both n := 1, from 2.7
  have s2_8 : ¬ (True ∧ ¬ (2 : ℤ) ∣ (1 : ℤ)) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := (1 : ℤ)) s2_7)
  -- 2.9. arithmetic
  have s2_9 : True ∧ ¬ (2 : ℤ) ∣ (1 : ℤ) := by norm_num
  exact s2_8 s2_9

end Parley.Proofs.Hammack.SumOfSquaresDivisibleByFour.SumOfSquaresDivisibleByFour
