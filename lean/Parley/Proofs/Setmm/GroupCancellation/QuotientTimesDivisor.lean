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
public import Parley.Proofs.Setmm.GroupCancellation.TheLeftInverse

/-! Written from proofs/setmm/group-cancellation.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.GroupCancellation.QuotientTimesDivisor

lemma quotient_times_divisor {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) :
    a * b⁻¹ * b = a := by
  -- 1. axi:group-inverse-closed a := b, from H3
  have s1 : b⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := b) (Set.mem_univ _))
  -- 2. axi:group-associative b := b⁻¹, c := b, from H2, H3, 1
  have s2 : a * b⁻¹ * b = a * (b⁻¹ * b) := by exact (Parley.Items.Stdlib.Groups.axi_group_associative (G := G) (a := a) (b := b⁻¹) (c := b) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  -- 3. substitute
  have s3 : a * b⁻¹ * b = a * (1 : G) := by
    have c1 : b⁻¹ * b = (1 : G) := by exact (Parley.Proofs.Setmm.GroupCancellation.TheLeftInverse.the_left_inverse (G := G) (a := b) (Set.mem_univ _))
    have row1 : a * b⁻¹ * b = a * (1 : G) := Eq.subst (motive := (fun t : G => a * b⁻¹ * b = a * t)) c1 s2
    exact row1
  -- 4. calculation
  calc a * b⁻¹ * b = a * (1 : G) := s3
    _ = a := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := a) (Set.mem_univ _))

end Parley.Proofs.Setmm.GroupCancellation.QuotientTimesDivisor
