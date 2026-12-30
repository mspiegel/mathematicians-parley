module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AListedNaturalWithoutAPoint

theorem a_listed_natural_without_a_point (m : ℤ) (hH1 : m ∈ ({(1 : ℤ), (2 : ℤ), (3 : ℤ)} : Set ℤ) \ ({(2 : ℤ)} : Set ℤ)) :
    0 ≤ m - 1 := by
  -- 1. mun:nat-minus-one
  exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := m) (Or.elim (hH1.1) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))) (fun h => Or.elim (h) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))))))

end Parley.Tests.Elaborator.ALetterFromAListedSet.AListedNaturalWithoutAPoint
