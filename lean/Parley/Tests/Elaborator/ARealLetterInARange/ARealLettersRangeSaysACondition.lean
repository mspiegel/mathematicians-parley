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

namespace Parley.Tests.Elaborator.ARealLetterInARange.ARealLettersRangeSaysACondition

theorem a_real_letters_range_says_a_condition (x : ℝ) (f : ℝ → ℝ) (hD1 : ∀ t : ℝ, f t = @ite _ (t ≥ 1) (Classical.propDecidable (t ≥ 1)) 1 t) (hH2 : ∃ m : ℤ, (m : ℝ) = x ∧ m ∈ Finset.Icc (1 : ℤ) (9 : ℤ)) :
    f x = 1 := by
  -- 1. D1, from H2
  simp (disch := omega) only [hD1 _, ↓ite_eq_left (show 1 ≤ x by obtain ⟨w, ew, hw⟩ := hH2; rw [← ew]; exact_mod_cast (Finset.mem_Icc.mp hw).1)]

end Parley.Tests.Elaborator.ARealLetterInARange.ARealLettersRangeSaysACondition
