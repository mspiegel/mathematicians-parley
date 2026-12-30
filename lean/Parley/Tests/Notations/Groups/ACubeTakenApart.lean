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

namespace Parley.Tests.Notations.Groups.ACubeTakenApart

theorem a_cube_taken_apart {C : Type*} [Group C] (c : C) (hH2 : c ∈ (Set.univ : Set C)) (hH3 : c ^ (3 : ℤ) = (1 : C)) :
    c ^ (2 : ℤ) * c = (1 : C) := by
  -- 1. mun:power-one, from H2
  have s1 : c ^ (1 : ℤ) = c := by exact (Parley.Items.Stdlib.Groups.mun_power_one (G := C) (g := c) (Set.mem_univ _))
  -- 2. calculation
  calc c ^ (2 : ℤ) * c = c ^ (2 : ℤ) * c ^ (1 : ℤ) := congrArg (fun t : C => c ^ (2 : ℤ) * t) s1.symm
    _ = c ^ (2 + 1 : ℤ) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_sum (G := C) (g := c) (Set.mem_univ _) (m := (2 : ℤ)) (n := (1 : ℤ))).symm
    _ = c ^ (3 : ℤ) := by norm_num
    _ = (1 : C) := hH3

end Parley.Tests.Notations.Groups.ACubeTakenApart
