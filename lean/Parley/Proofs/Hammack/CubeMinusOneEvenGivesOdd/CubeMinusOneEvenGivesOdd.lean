module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/hammack/cube-minus-one-even-gives-odd.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.CubeMinusOneEvenGivesOdd.CubeMinusOneEvenGivesOdd

theorem cube_minus_one_even_gives_odd (x : ℤ) (hH2 : (2 : ℤ) ∣ x ^ 3 - 1) :
    (True ∧ ¬ (2 : ℤ) ∣ x) := by
  -- 1. mun:even-or-odd n := x
  have s1 : (2 : ℤ) ∣ x ∨ True ∧ ¬ (2 : ℤ) ∣ x := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := x))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. obtain k: mun:even-form, from C1
    obtain ⟨k, s2_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := x))).mp hC1
    -- 2.2. calculation
    have s2_2 : x ^ 3 - 1 = 2 * (4 * k ^ 3 - 1) + 1 := by
      calc x ^ 3 - 1 = (2 * k) ^ 3 - 1 := congrArg (fun t : ℤ => t ^ 3 - 1) s2_1
        _ = 2 * (4 * k ^ 3 - 1) + 1 := by ring1
    -- 2.3. mun:odd-form n := x³ − 1, from 2.2
    have s2_3 : True ∧ ¬ (2 : ℤ) ∣ x ^ 3 - 1 := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := x ^ 3 - 1))).mpr ⟨4 * k ^ 3 - 1, s2_2⟩
    -- 2.4. mun:not-both n := x³ − 1, from H2
    have s2_4 : ¬ (True ∧ ¬ (2 : ℤ) ∣ x ^ 3 - 1) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := x ^ 3 - 1) hH2)
    exact absurd s2_3 s2_4
  · skip
    exact hC2

end Parley.Proofs.Hammack.CubeMinusOneEvenGivesOdd.CubeMinusOneEvenGivesOdd
