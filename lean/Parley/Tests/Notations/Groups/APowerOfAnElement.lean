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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/notations/groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Groups.APowerOfAnElement

theorem a_power_of_an_element {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) :
    (g ^ (3 : ℤ) = g ^ (2 : ℤ) * g ∧ g ^ (-2 : ℤ) * g ^ (2 : ℤ) = (1 : G)) := by
  -- 1. mun:power-one, from H2
  have s1 : g ^ (1 : ℤ) = g := by exact (Parley.Items.Stdlib.Groups.mun_power_one (G := G) (g := g) (Set.mem_univ _))
  -- 2. calculation
  have s2 : g ^ (3 : ℤ) = g ^ (2 : ℤ) * g := by
    calc g ^ (3 : ℤ) = g ^ (2 + 1 : ℤ) := by norm_num
      _ = g ^ (2 : ℤ) * g ^ (1 : ℤ) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_sum (G := G) (g := g) (Set.mem_univ _) (m := (2 : ℤ)) (n := (1 : ℤ)))
      _ = g ^ (2 : ℤ) * g := congrArg (fun t : G => g ^ (2 : ℤ) * t) s1
  -- 3. calculation
  have s3 : g ^ (-2 : ℤ) * g ^ (2 : ℤ) = (1 : G) := by
    calc g ^ (-2 : ℤ) * g ^ (2 : ℤ) = g ^ (-2 + 2 : ℤ) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_sum (G := G) (g := g) (Set.mem_univ _) (m := (-2 : ℤ)) (n := (2 : ℤ))).symm
      _ = g ^ (0 : ℤ) := by norm_num
      _ = (1 : G) := by exact (Parley.Items.Stdlib.Groups.mun_power_zero (G := G) (g := g) (Set.mem_univ _))
  -- 4. join 2, 3
  exact ⟨s2, s3⟩

end Parley.Tests.Notations.Groups.APowerOfAnElement
