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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-substitute-row-read-at-its-reasons-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASubstituteRowReadAtItsReasonsEquation.ARowPuttingADomainByAnItem

theorem a_row_putting_a_domain_by_an_item (P : Set ℝ) (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH5 : P ⊆ D) :
    P ⊆ D := by
  -- 1. substitute
  have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_domain (X := D) (f := f) (c := c)).symm
  have row1 : P ⊆ D := Eq.subst (motive := (fun t : Set ℝ => P ⊆ t)) c1 hH5
  exact row1

end Parley.Tests.Elaborator.ASubstituteRowReadAtItsReasonsEquation.ARowPuttingADomainByAnItem
