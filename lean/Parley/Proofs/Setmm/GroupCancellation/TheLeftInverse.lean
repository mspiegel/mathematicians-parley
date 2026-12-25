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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/setmm/group-cancellation.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.GroupCancellation.TheLeftInverse

lemma the_left_inverse {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) :
    a⁻¹ * a = (1 : G) := by
  -- 1. axi:group-identity-closed
  have s1 : (1 : G) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := G))
  -- 2. axi:group-inverse-closed, from H2
  have s2 : a⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := a) (Set.mem_univ _))
  -- 3. axi:group-closed a := a⁻¹, b := a, from H2, 2
  have s3 : a⁻¹ * a ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a⁻¹) (b := a) (Set.mem_univ _) (Set.mem_univ _))
  -- 4. axi:group-inverse-closed a := a⁻¹·a, from 3
  have s4 : (a⁻¹ * a)⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := a⁻¹ * a) (Set.mem_univ _))
  -- 5. axi:group-associative a := a⁻¹, b := a, c := a⁻¹·a, from H2, 2, 3
  have s5 : a⁻¹ * a * (a⁻¹ * a) = a⁻¹ * (a * (a⁻¹ * a)) := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := a⁻¹) (b := a) (c := a⁻¹ * a) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  -- 6. axi:group-associative b := a⁻¹, c := a, from H2, 2
  have s6 : a * (a⁻¹ * a) = a * a⁻¹ * a := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := a) (b := a⁻¹) (c := a) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).symm
  -- 7. substitute
  have s7 : a * (a⁻¹ * a) = (1 : G) * a := by
    have c1 : a * a⁻¹ = (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := a) (Set.mem_univ _))
    have row1 : a * (a⁻¹ * a) = (1 : G) * a := Eq.subst (motive := (fun t : G => a * (a⁻¹ * a) = t * a)) c1 s6
    exact row1
  -- 8. axi:group-associative a := a⁻¹, b := e, c := a, from H2, 1, 2
  have s8 : a⁻¹ * ((1 : G) * a) = a⁻¹ * (1 : G) * a := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := a⁻¹) (b := (1 : G)) (c := a) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).symm
  -- 9. substitute
  have s9 : a⁻¹ * ((1 : G) * a) = a⁻¹ * a := by
    have c1 : a⁻¹ * (1 : G) = a⁻¹ := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := a⁻¹) (Set.mem_univ _))
    have row1 : a⁻¹ * ((1 : G) * a) = a⁻¹ * a := Eq.subst (motive := (fun t : G => a⁻¹ * ((1 : G) * a) = t * a)) c1 s8
    exact row1
  -- 10. substitute a·(a⁻¹·a) = e·a (line 7) into line 5
  have s10 : a⁻¹ * a * (a⁻¹ * a) = a⁻¹ * ((1 : G) * a) := Eq.subst (motive := (fun t : G => a⁻¹ * a * (a⁻¹ * a) = a⁻¹ * t)) s7 s5
  -- 11. calculation
  have s11 : a⁻¹ * a * (a⁻¹ * a) = a⁻¹ * a := by
    calc a⁻¹ * a * (a⁻¹ * a) = a⁻¹ * ((1 : G) * a) := s10
      _ = a⁻¹ * a := s9
  -- 12. axi:group-associative a := a⁻¹·a, b := a⁻¹·a, c := (a⁻¹·a)⁻¹, from 3, 4
  have s12 : a⁻¹ * a * (a⁻¹ * a) * (a⁻¹ * a)⁻¹ = a⁻¹ * a * (a⁻¹ * a * (a⁻¹ * a)⁻¹) := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := a⁻¹ * a) (b := a⁻¹ * a) (c := (a⁻¹ * a)⁻¹) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  -- 13. substitute (a⁻¹·a)·(a⁻¹·a) = a⁻¹·a (line 11) into line 12
  have s13 : a⁻¹ * a * (a⁻¹ * a)⁻¹ = a⁻¹ * a * (a⁻¹ * a * (a⁻¹ * a)⁻¹) := Eq.subst (motive := (fun t : G => t * (a⁻¹ * a)⁻¹ = a⁻¹ * a * (a⁻¹ * a * (a⁻¹ * a)⁻¹))) s11 s12
  -- 14. substitute
  have s14 : (1 : G) = a⁻¹ * a * (1 : G) := by
    have c1 : a⁻¹ * a * (a⁻¹ * a)⁻¹ = (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := a⁻¹ * a) (Set.mem_univ _))
    have row1 : (1 : G) = a⁻¹ * a * (1 : G) := Eq.subst (motive := (fun t : G => t = a⁻¹ * a * t)) c1 s13
    exact row1
  -- 15. calculation
  calc a⁻¹ * a = a⁻¹ * a * (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := a⁻¹ * a) (Set.mem_univ _)).symm
    _ = (1 : G) := s14.symm

end Parley.Proofs.Setmm.GroupCancellation.TheLeftInverse
