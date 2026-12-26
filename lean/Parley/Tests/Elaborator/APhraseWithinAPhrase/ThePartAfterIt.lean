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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.APhraseWithinAPhrase

/-! Written from tests/elaborator/a-phrase-within-a-phrase.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseWithinAPhrase.ThePartAfterIt

theorem the_part_after_it (a : ℤ) (b : ℤ) (c : ℤ) (hH4 : (b < a ∧ a < c) ∧ (∃ k : ℤ, a = 2 * k)) :
    (∃ k : ℤ, a = 2 * k) := by
  -- 1. D2, from H4
  exact hH4.2

end Parley.Tests.Elaborator.APhraseWithinAPhrase.ThePartAfterIt
