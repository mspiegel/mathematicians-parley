module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-map-by-its-rule-in-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapByItsRuleInAlgebra.ADomainNamedByADefine

theorem a_domain_named_by_a_define (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (C : ℝ) (h : ℝ → ℝ) (hH3 : Set.MapsTo h D (Set.univ : Set ℝ)) :
    D = D := by
  set H : Set ℝ := D with hD1
  -- 1. mun:function-domain f := h, Y := ℝ, from D1, H3
  have s1 : H = D := by simp only [hD1] at ⊢
  -- 2. substitute H = the domain of h (D1) into line 1
  exact Eq.subst (motive := (fun t : Set ℝ => t = D)) hD1 s1

end Parley.Tests.Elaborator.AMapByItsRuleInAlgebra.ADomainNamedByADefine
