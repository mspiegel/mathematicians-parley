module

public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Setmm.TriangularNumberInteger.TriangularNumberInteger

/-! Written from proofs/setmm/odd-square-less-one-over-eight.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.OddSquareLessOneOverEight.OddSquareLessOneOverEight

theorem odd_square_less_one_over_eight (n : ℤ) (hH2 : True ∧ ¬ (2 : ℤ) ∣ n) :
    (∃ m : ℤ, (m : ℚ) = ((n : ℚ) ^ 2 - 1) / 8) := by
  -- 1. obtain k: mun:odd-form, from H2
  obtain ⟨k, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mp hH2
  -- 2. algebra, from 1
  have s2 : ((n : ℚ) ^ 2 - 1) / 8 = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
    have s1_w : (n : ℚ) = 2 * (k : ℚ) + 1 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s1; push_cast at hyp; linear_combination hyp
    linear_combination ((4 * (k : ℚ) + 2 * (n : ℚ) + 2) / (((8 : ℚ)) * ((2 : ℚ)))) * s1_w
  -- 3. thm:triangular-number-integer n := k
  have s3 : ∃ m : ℤ, (m : ℚ) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by exact (Parley.Proofs.Setmm.TriangularNumberInteger.TriangularNumberInteger.triangular_number_integer (n := k))
  -- 4. membership, from 2, 3
  exact s3.imp (fun _ hyp => hyp.trans (s2).symm)

end Parley.Proofs.Setmm.OddSquareLessOneOverEight.OddSquareLessOneOverEight
