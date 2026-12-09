module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/setmm/group-inverses.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.GroupInverses.GroupLeftInverse

lemma group_left_inverse {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) :
    a⁻¹ * a = (1 : G) := by
  -- 1. axi:group-identity-closed
  have s1 : (1 : G) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := G))
  set b : G := a⁻¹ with hD1
  set c : G := b⁻¹ with hD2
  -- 2. axi:group-inverse-closed, from D1, H2
  have s2 : b ∈ (Set.univ : Set G) := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := a) (Set.mem_univ _)); push_cast at h; exact h)
  -- 3. axi:group-inverse-closed a := b, from D2, 2
  have s3 : c ∈ (Set.univ : Set G) := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := b) (Set.mem_univ _)); push_cast at h; exact h)
  -- 4. axi:group-closed a := b, b := a, from H2, 2
  have s4 : b * a ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := b) (b := a) (Set.mem_univ _) (Set.mem_univ _))
  -- 5. axi:group-closed a := b, b := c, from 2, 3
  have s5 : b * c ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := b) (b := c) (Set.mem_univ _) (Set.mem_univ _))
  -- 6. axi:group-inverse a := b, from D2, 2
  have s6 : b * c = (1 : G) := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := b) (Set.mem_univ _)); push_cast at h; exact h)
  -- 7. axi:group-inverse, from D1, H2
  have s7 : a * b = (1 : G) := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := a) (Set.mem_univ _)); push_cast at h; exact h)
  -- 8. calculation
  have s8 : a * (b * c) = (1 : G) * c := by
    calc a * (b * c) = a * b * c := (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := a) (b := b) (c := c) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).symm
      _ = (1 : G) * c := congrArg (fun t : G => t * c) s7
  -- 9. axi:group-identity a := b, from 2
  have s9 : b * (1 : G) = b := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := b) (Set.mem_univ _))
  -- 10. calculation
  calc a⁻¹ * a = b * a := by simp (disch := omega) only [hD1]
    _ = b * a * (1 : G) := (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := b * a) (Set.mem_univ _)).symm
    _ = b * a * (b * c) := congrArg (fun t : G => b * a * t) s6.symm
    _ = b * (a * (b * c)) := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := b) (b := a) (c := b * c) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
    _ = b * ((1 : G) * c) := congrArg (fun t : G => b * t) s8
    _ = b * (1 : G) * c := (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := b) (b := (1 : G)) (c := c) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).symm
    _ = b * c := congrArg (fun t : G => t * c) s9
    _ = (1 : G) := s6

end Parley.Proofs.Setmm.GroupInverses.GroupLeftInverse
