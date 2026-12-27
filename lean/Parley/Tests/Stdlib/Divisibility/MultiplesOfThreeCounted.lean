module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Divisibility.CountOfMultiples

/-! Written from tests/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Divisibility.MultiplesOfThreeCounted

theorem multiples_of_three_counted (n : ℤ) (hH1 : 0 ≤ n) :
    ({k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | (3 : ℤ) ∣ k}.ncard : ℤ) = ⌊(n : ℝ) / 3⌋ := by
  -- 1. thm:count-of-multiples x := n, d := 3
  have hI : ({m ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | (3 : ℤ) ∣ m}.ncard : ℤ) = ⌊(n : ℝ) / 3⌋ := by (have hyp := ((Parley.Stdlib.Divisibility.CountOfMultiples.count_of_multiples (x := n) hH1 (d := (3 : ℤ)) (by norm_num))); push_cast at hyp ⊢; exact hyp)
  exact hI

end Parley.Tests.Stdlib.Divisibility.MultiplesOfThreeCounted
