module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Setmm.GroupInverses.GroupLeftIdentity
public import Parley.Proofs.Setmm.GroupInverses.GroupLeftInverse

/-! Written from proofs/setmm/group-inverses.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.GroupInverses.GroupInverseByLeft

theorem group_inverse_by_left {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) :
    (a⁻¹ = b ↔ b * a = (1 : G)) := by
  -- the theorem. both directions
  constructor
  · skip
    intro hD1
    -- 1. lem:group-left-inverse, from H2
    have s1 : a⁻¹ * a = (1 : G) := by exact (Parley.Proofs.Setmm.GroupInverses.GroupLeftInverse.group_left_inverse (G := G) (a := a) (Set.mem_univ _))
    -- 2. substitute a⁻¹ = b (D1) into line 1
    exact Eq.subst (motive := (fun t : G => t * a = (1 : G))) hD1 s1
  · skip
    intro hD2
    -- 3. axi:group-inverse-closed, from H2
    have s3 : a⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := a) (Set.mem_univ _))
    -- 4. axi:group-inverse, from H2
    have s4 : a * a⁻¹ = (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := a) (Set.mem_univ _))
    -- 5. calculation
    calc a⁻¹ = (1 : G) * a⁻¹ := by exact (Parley.Proofs.Setmm.GroupInverses.GroupLeftIdentity.group_left_identity (G := G) (a := a⁻¹) (Set.mem_univ _)).symm
      _ = b * a * a⁻¹ := congrArg (fun t : G => t * a⁻¹) hD2.symm
      _ = b * (a * a⁻¹) := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := b) (b := a) (c := a⁻¹) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
      _ = b * (1 : G) := congrArg (fun t : G => b * t) s4
      _ = b := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := b) (Set.mem_univ _))

end Parley.Proofs.Setmm.GroupInverses.GroupInverseByLeft
