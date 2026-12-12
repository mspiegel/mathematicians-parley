module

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

/-! Written from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.AConditionARangeImplies

theorem a_condition_a_range_implies (x : ℤ) (f : ℤ → ℤ) (hD1 : ∀ t : ℤ, f t = @ite _ (t ≥ 1) (Classical.propDecidable (t ≥ 1)) 1 t) (hH2 : x ∈ Finset.Icc (1 : ℤ) (9 : ℤ)) :
    f x = 1 := by
  -- 1. D1, from H2
  simp (disch := omega) only [hD1 _, ↓ite_eq_left (Finset.mem_Icc.mp hH2).1]

end Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.AConditionARangeImplies
