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

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.ForAllWhereANaturalIsAsked

theorem for_all_where_a_natural_is_asked :
    (∀ m ∈ ({(1 : ℤ), (3 : ℤ)} : Set ℤ), 0 ≤ m - 1) := by
  -- 1. mun:nat-minus-one
  intro m h_m; (exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := m) (Or.elim (h_m) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))))))

end Parley.Tests.Elaborator.ALetterFromAListedSet.ForAllWhereANaturalIsAsked
