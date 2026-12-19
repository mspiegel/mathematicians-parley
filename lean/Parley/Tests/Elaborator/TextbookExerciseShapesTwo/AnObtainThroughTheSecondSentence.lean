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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/elaborator/textbook-exercise-shapes-two.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TextbookExerciseShapesTwo.AnObtainThroughTheSecondSentence

theorem an_obtain_through_the_second_sentence (a : ℤ) (b : ℤ) (hH3 : (True ∧ ¬ (2 : ℤ) ∣ a) ∧ True ∧ ¬ (2 : ℤ) ∣ b) :
    (∃ j : ℤ, b = 2 * j + 1) := by
  -- 1. obtain j: mun:odd-form n := b, from H3
  obtain ⟨j, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := b))).mp hH3.2
  -- 2. exhibit, from 1
  exact ⟨j, s1⟩

end Parley.Tests.Elaborator.TextbookExerciseShapesTwo.AnObtainThroughTheSecondSentence
