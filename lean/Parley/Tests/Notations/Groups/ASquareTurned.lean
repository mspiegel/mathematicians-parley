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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/notations/groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Groups.ASquareTurned

theorem a_square_turned {P : Type*} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) :
    b⁻¹ * a ^ (2 : ℤ) * b * a ^ (2 : ℤ) = (1 : P) := by
  -- 1. calculation
  calc b⁻¹ * a ^ (2 : ℤ) * b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * a ^ (2 : ℤ) := congrArg (fun t : P => t * a ^ (2 : ℤ)) hH4
    _ = a ^ (-2 + 2 : ℤ) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_sum (G := P) (g := a) (Set.mem_univ _) (m := (-2 : ℤ)) (n := (2 : ℤ))).symm
    _ = a ^ (0 : ℤ) := by norm_num
    _ = (1 : P) := by exact (Parley.Items.Stdlib.Groups.mun_power_zero (G := P) (g := a) (Set.mem_univ _))

end Parley.Tests.Notations.Groups.ASquareTurned
