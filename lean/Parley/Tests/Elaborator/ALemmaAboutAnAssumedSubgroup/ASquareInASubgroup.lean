module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-lemma-about-an-assumed-subgroup.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInASubgroup

lemma a_square_in_a_subgroup {G : Type*} [Group G] (H : Subgroup G) (h : G) (hH3 : h ∈ (H : Set G)) :
    h * h ∈ (H : Set G) := by
  -- 1. mun:subgroup-closed a := h, b := h, from H2, H3
  exact (Parley.Items.Stdlib.Groups.mun_subgroup_closed (G := G) (H := H) (a := h) hH3 (b := h) hH3)

end Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInASubgroup
