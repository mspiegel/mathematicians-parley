module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AListedNaturalByLetters

theorem a_listed_natural_by_letters (k : ℤ) (hH1 : 0 < k) (j : ℤ) (hH2 : 0 < j) (m : ℤ) (hH3 : m ∈ ({k, j + 1, (7 : ℤ)} : Set ℤ)) :
    0 ≤ m - 1 := by
  -- 1. mun:nat-minus-one
  exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := m) (Or.elim (hH3) (fun h => lt_of_lt_of_eq (hH1) (Eq.symm (h))) (fun h => Or.elim (h) (fun h => lt_of_lt_of_eq (add_pos (hH2) (by norm_num)) (Eq.symm (h))) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))))))

end Parley.Tests.Elaborator.ALetterFromAListedSet.AListedNaturalByLetters
