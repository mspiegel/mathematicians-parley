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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-let-requiring-a-value-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetRequiringAValueMembership.ALetWhoseRequiresLineReadsAValueMembershipOffItsLines

theorem a_let_whose_requires_line_reads_a_value_membership_off_its_lines (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ D) (e : ℝ) :
    e ≤ max e (f c + 1) := by
  set M : ℝ := max e (f c + 1) with hD1
  -- 1. mun:le-max x := e, y := f(c) + 1, from D1
  have s1a : e ≤ M := by
    simp only [hD1] at ⊢
    exact (Parley.Items.Stdlib.Numbers.mun_le_max_1 (x := e) (y := f c + 1))
  have s1b : f c + 1 ≤ M := by
    simp only [hD1] at ⊢
    exact (Parley.Items.Stdlib.Numbers.mun_le_max_2 (x := e) (y := f c + 1))
  -- 2. substitute
  have c1 : M = max e (f c + 1) := congrArg (fun t : ℝ => t) hD1
  have row1 : e ≤ max e (f c + 1) := Eq.subst (motive := (fun t : ℝ => e ≤ t)) c1 s1a
  exact row1

end Parley.Tests.Elaborator.ALetRequiringAValueMembership.ALetWhoseRequiresLineReadsAValueMembershipOffItsLines
