module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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

/-! Written from tests/elaborator/a-real-letter-in-a-range.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARealLetterInARange.ARealLetterAtMostALetter

theorem a_real_letter_at_most_a_letter (n : ℤ) (hH1 : 0 < n) (s : ℝ) (hH3 : ∃ m : ℤ, (m : ℝ) = s ∧ m ∈ Finset.Icc (0 : ℤ) n) :
    s + 1 ≤ (n : ℝ) + 1 := by
  -- 1. inequalities, from H3
  linarith only [(show s ≤ (n : ℝ) by obtain ⟨w, ew, hw⟩ := hH3; rw [← ew]; exact_mod_cast (Finset.mem_Icc.mp hw).2)]

end Parley.Tests.Elaborator.ARealLetterInARange.ARealLetterAtMostALetter
