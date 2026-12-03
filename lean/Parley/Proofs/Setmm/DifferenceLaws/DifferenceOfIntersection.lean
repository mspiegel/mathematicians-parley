module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/difference-laws.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.DifferenceLaws.DifferenceOfIntersection

theorem difference_of_intersection {α : Type*} [Nonempty α] (A : Set α) (B : Set α) :
    A \ (A ∩ B) = A \ B := by
  -- 1. proof
  have s1 : ∀ u ∈ A \ (A ∩ B), u ∈ A \ B := by
    intro u hK1
    -- 1.1. def:difference, from K1
    have s1_1 : u ∈ A ∧ ¬ u ∈ A ∩ B := ⟨by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := A ∩ B) (u := u))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := A ∩ B) (u := u))).mp hK1).2⟩
    -- 1.2. contradiction
    have s1_2 : ¬ u ∈ B := by
      intro hS1
      -- 1.2.1. join S1, 1.1
      have s1_2_1 : u ∈ A ∧ u ∈ B := ⟨s1_1.1, hS1⟩
      -- 1.2.2. def:intersection, from 1.2.1
      have s1_2_2 : u ∈ A ∩ B := ((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := B) (u := u))).mpr ⟨s1_2_1.1, s1_2_1.2⟩
      exact s1_1.2 s1_2_2
    -- 1.3. join 1.1, 1.2
    have s1_3 : u ∈ A ∧ ¬ u ∈ B := ⟨s1_1.1, s1_2⟩
    -- 1.4. def:difference, from 1.3
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B) (u := u))).mpr ⟨s1_3.1, s1_3.2⟩
  -- 2. def:subset, from 1
  have s2 : A \ (A ∩ B) ⊆ A \ B := ((Parley.Items.Stdlib.Sets.def_subset (X := A \ (A ∩ B)) (Y := A \ B))).mpr s1
  -- 3. proof
  have s3 : ∀ u ∈ A \ B, u ∈ A \ (A ∩ B) := by
    intro u hK2
    -- 3.1. def:difference, from K2
    have s3_1 : u ∈ A ∧ ¬ u ∈ B := ⟨by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B) (u := u))).mp hK2).1, by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B) (u := u))).mp hK2).2⟩
    -- 3.2. contradiction
    have s3_2 : ¬ u ∈ A ∩ B := by
      intro hS2
      -- 3.2.1. def:intersection, from S2
      have s3_2_1 : u ∈ A ∧ u ∈ B := ⟨by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := B) (u := u))).mp hS2).1, by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := B) (u := u))).mp hS2).2⟩
      -- 3.2.2. restate 3.2.1
      have s3_2_2 : u ∈ B := by exact s3_2_1.2
      exact s3_1.2 s3_2_2
    -- 3.3. join 3.1, 3.2
    have s3_3 : u ∈ A ∧ ¬ u ∈ A ∩ B := ⟨s3_1.1, s3_2⟩
    -- 3.4. def:difference, from 3.3
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := A ∩ B) (u := u))).mpr ⟨s3_3.1, s3_3.2⟩
  -- 4. def:subset, from 3
  have s4 : A \ B ⊆ A \ (A ∩ B) := ((Parley.Items.Stdlib.Sets.def_subset (X := A \ B) (Y := A \ (A ∩ B)))).mpr s3
  -- 5. mun:subset-antisymmetric, from 2, 4
  exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := A \ (A ∩ B)) (Y := A \ B) s2 s4)

end Parley.Proofs.Setmm.DifferenceLaws.DifferenceOfIntersection
