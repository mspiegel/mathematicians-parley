module

public import Functions
public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.EveryPowerByInduction

theorem every_power_by_induction {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (u : G) (hH3 : u ∈ (Set.univ : Set G)) (v : G) (hH4 : v ∈ (Set.univ : Set G)) (hH5 : g * u = v * g) :
    (∀ k : ℤ, 0 ≤ k → g * u ^ k = v ^ k * g) := by
  -- 1. induction on k starting at 0
  intro k h_k
  replace h_k : 0 ≤ k := by omega
  induction k, h_k using LeanBridges.Functions.le_induction with
  | base =>
    -- 1.1. group algebra
    group_words
  | succ k hK hIH =>
    -- 1.2. calculation
    calc g * u ^ (k + 1) = v ^ k * g * u := LeanBridges.Groups.multiplied_equation (1 : G) u hIH (by group_words) (by group_words)
      _ = v ^ (k + 1) * g := LeanBridges.Groups.multiplied_equation (v ^ k) (1 : G) hH5 (by group_words) (by group_words)

end Parley.Tests.Elaborator.GroupAlgebra.EveryPowerByInduction
