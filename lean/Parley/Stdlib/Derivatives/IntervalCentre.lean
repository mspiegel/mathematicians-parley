module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.IntervalCentre

theorem interval_centre (a : ℝ) (δ : ℝ) (hH3 : δ > 0) :
    a ∈ (Set.Ioo (a - δ) (a + δ) : Set ℝ) := by
  -- 1. inequalities
  have s1 : a - δ < a := by linarith only [hH3]
  -- 2. inequalities
  have s2 : a < a + δ := by linarith only [hH3]
  -- 3. def:open-interval a := a − δ, b := a + δ, x := a, from 1, 2
  exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := a) (a := a - δ) (b := a + δ))).mpr ⟨⟨by trivial, s1⟩, s2⟩

end Parley.Stdlib.Derivatives.IntervalCentre
