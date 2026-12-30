module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AValueWhereANaturalIsAsked

theorem a_value_where_a_natural_is_asked {α : Type*} [Nonempty α] (D : Set α) (f : α → ℤ) (hH2 : Set.MapsTo f D (Set.univ : Set ℤ)) (x : α) (hH3 : x ∈ D) (hH4 : f x ∈ ({(2 : ℤ), (5 : ℤ)} : Set ℤ)) :
    0 ≤ f x - 1 := by
  -- 1. mun:nat-minus-one, from H4
  exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := f x) (Or.elim (hH4) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h))) (fun h => lt_of_lt_of_eq (by norm_num) (Eq.symm (h)))))

end Parley.Tests.Elaborator.ALetterFromAListedSet.AValueWhereANaturalIsAsked
