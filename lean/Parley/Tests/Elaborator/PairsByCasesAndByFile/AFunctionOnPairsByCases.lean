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

/-! Written from tests/elaborator/pairs-by-cases-and-by-file.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.PairsByCasesAndByFile.AFunctionOnPairsByCases

theorem a_function_on_pairs_by_cases (a : ℤ) (b : ℤ) (g : ℤ × ℤ → ℤ) (hD2 : ∀ x : ℤ, ∀ y : ℤ, g (x, y) = @ite _ (x < y) (Classical.propDecidable (x < y)) x y) (hH3 : a < b) :
    g (a, b) = a := by
  -- 1. D2, from H3
  simp (disch := omega) only [hD2 _ _, ↓ite_eq_left hH3]

end Parley.Tests.Elaborator.PairsByCasesAndByFile.AFunctionOnPairsByCases
