module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from proofs/hammack/quadratic-over-linear-diverges.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.QuadraticOverLinearDiverges.DenominatorPositive

lemma denominator_positive (n : ℤ) (hH1 : 0 < n) :
    3 * n - 1 > 0 := by
  -- 1. inequalities, from H1
  have s1 : n ≥ 1 := by linarith only [hH1]
  -- 2. inequalities
  have s2 : 3 * n - 1 ≥ 2 := by linarith only [s1]
  -- 3. inequalities, from 2
  linarith only [s2]

end Parley.Proofs.Hammack.QuadraticOverLinearDiverges.DenominatorPositive
