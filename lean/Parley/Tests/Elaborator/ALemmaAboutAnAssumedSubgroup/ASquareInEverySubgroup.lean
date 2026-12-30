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
public import Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInASubgroup

/-! Written from tests/elaborator/a-lemma-about-an-assumed-subgroup.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInEverySubgroup

theorem a_square_in_every_subgroup {P : Type*} [Group P] :
    (∀ X ∈ 𝒫 (Set.univ : Set P), LeanBridges.Groups.IsSubgroup X → (∀ h ∈ X, h * h ∈ X)) := by
  -- 1. proof
  intro X hK1
  intro hA1
  -- 1.1. lem:a-square-in-a-subgroup G := P, from A1
  intro h h_h; (exact (Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInASubgroup.a_square_in_a_subgroup (G := P) (H := hA1.subgroup) (h := h) h_h))

end Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInEverySubgroup
