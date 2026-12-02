module

public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-group-named-otherwise.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupNamedOtherwise.AGroupNamedH

theorem a_group_named_h {H : Type*} [Group H] (a : H) (hH2 : a ∈ (Set.univ : Set H)) :
    (a * a = a ↔ a = (1 : H)) := by
  -- 1. axi:group-identity-closed
  have s1 : (1 : H) ∈ (Set.univ : Set H) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := H))
  -- 2. axi:group-identity, from H2
  have s2 : a * (1 : H) = a := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := H) (a := a) (Set.mem_univ _))
  -- 3. both directions
  constructor
  · skip
    intro hD1
    -- 3.1. calculation
    have s3_1 : a * a = a * (1 : H) := by
      calc a * a = a := hD1
        _ = a * (1 : H) := s2.symm
    -- 3.2. thm:group-cancel b := e, g := a, from H2, 1, 3.1
    exact (Parley.Items.Stdlib.Groups.thm_group_cancel (G := H) (a := a) (b := (1 : H)) (g := a) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) s3_1)
  · skip
    intro hD2
    -- 3.3. calculation
    calc a * a = a * (1 : H) := congrArg (fun t : H => a * t) hD2
      _ = a := s2

end Parley.Tests.Elaborator.AGroupNamedOtherwise.AGroupNamedH
