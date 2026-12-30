module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/notations/groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Groups.APowerOfAPower

theorem a_power_of_a_power {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (n : ℤ) :
    (g ^ n) ^ (2 : ℤ) = g ^ (2 * n) := by
  -- 1. algebra
  have s1 : n * 2 = 2 * n := by ring1
  -- 2. calculation
  calc (g ^ n) ^ (2 : ℤ) = g ^ (n * 2) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_power (G := G) (g := g) (Set.mem_univ _) (m := n) (n := (2 : ℤ))).symm
    _ = g ^ (2 * n) := congrArg (fun t : ℤ => g ^ t) s1

end Parley.Tests.Notations.Groups.APowerOfAPower
