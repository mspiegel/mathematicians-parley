module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.AnObtainedGroup.ASquareInASubgroup

/-! Written from tests/elaborator/an-obtained-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnObtainedGroup.SaidOfEverySubgroup

theorem said_of_every_subgroup {P : Type*} [Group P] :
    (∀ H ∈ 𝒫 (Set.univ : Set P), LeanBridges.Groups.IsSubgroup H → (∀ h ∈ H, h * h ∈ H)) := by
  -- 1. proof
  intro H hK1
  intro hA1
  -- 1.1. lem:a-square-in-a-subgroup G := P, from A1
  intro h h_h; (exact (Parley.Tests.Elaborator.AnObtainedGroup.ASquareInASubgroup.a_square_in_a_subgroup (G := P) (H := hA1.subgroup) (h := h) h_h))

end Parley.Tests.Elaborator.AnObtainedGroup.SaidOfEverySubgroup
