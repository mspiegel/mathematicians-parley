module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/intersection-subsets.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.IntersectionSubsets.IntersectionSubsetRight

theorem intersection_subset_right {α : Type*} [Nonempty α] (A : Set α) (B : Set α) :
    A ∩ B ⊆ B := by
  -- the theorem. proof
  have hG : ∀ u ∈ A ∩ B, u ∈ B := by
    intro u hK1
    -- 1. def:intersection, from K1
    have s1 : u ∈ A ∧ u ∈ B := ⟨by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := B) (u := u))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := B) (u := u))).mp hK1).2⟩
    -- 2. restate 1
    exact s1.2
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := A ∩ B) (Y := B))).mpr hG

end Parley.Proofs.Setmm.IntersectionSubsets.IntersectionSubsetRight
