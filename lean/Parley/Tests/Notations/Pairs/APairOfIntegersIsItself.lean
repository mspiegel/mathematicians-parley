module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets

/-! Written from tests/notations/pairs.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Pairs.APairOfIntegersIsItself

theorem a_pair_of_integers_is_itself (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((a, b) : ℤ × ℤ) = (c, d)) :
    b = d := by
  -- 1. mun:pair-parts-equal, from H5
  have s1 : a = c ∧ b = d := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := a) (b := b) (c := c) (d := d))).mp hH5).1, by exact (((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := a) (b := b) (c := c) (d := d))).mp hH5).2⟩
  -- 2. restate 1
  exact s1.2

end Parley.Tests.Notations.Pairs.APairOfIntegersIsItself
