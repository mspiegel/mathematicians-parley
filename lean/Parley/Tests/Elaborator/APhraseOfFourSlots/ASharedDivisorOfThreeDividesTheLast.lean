module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.APhraseOfFourSlots

/-! Written from tests/elaborator/a-phrase-of-four-slots.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseOfFourSlots.ASharedDivisorOfThreeDividesTheLast

theorem a_shared_divisor_of_three_divides_the_last (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((True ∧ d ∣ a) ∧ d ∣ b) ∧ d ∣ c) :
    d ∣ c := by
  -- 1. D1, from H5
  have s1 : ((True ∧ d ∣ a) ∧ d ∣ b) ∧ d ∣ c := ⟨⟨⟨by trivial, hH5.1.1.2⟩, hH5.1.2⟩, hH5.2⟩
  -- 2. restate 1
  exact s1.2

end Parley.Tests.Elaborator.APhraseOfFourSlots.ASharedDivisorOfThreeDividesTheLast
