module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/size-of-union.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.SizeOfUnion.UnionSplit

lemma union_split {α : Type*} [Nonempty α] (A : Set α) (B : Set α) :
    A ∪ B \ A = A ∪ B := by
  -- 1. proof
  have s1 : ∀ u ∈ A ∪ B \ A, u ∈ A ∪ B := by
    intro u hK1
    -- 1.1. def:union Y := A, Z := B ∖ A, from K1
    have s1_1 : u ∈ A ∨ u ∈ B \ A := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := A) (Z := B \ A) (u := u))).mp hK1
    -- 1.2. cases, from 1.1
    rcases s1_1 with hC1 | hC2
    · skip
      -- 1.2.1. mun:in-union-left Y := A, Z := B, from C1
      exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := A) (Z := B) (u := u) hC1)
    · skip
      -- 1.2.2. def:difference Y := B, Z := A, from C2
      have s1_2_2a : u ∈ B := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := B) (Z := A) (u := u))).mp hC2).1
      have s1_2_2b : ¬ u ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := B) (Z := A) (u := u))).mp hC2).2
      -- 1.2.3. mun:in-union-right Y := A, Z := B, from 1.2.2
      exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := A) (Z := B) (u := u) s1_2_2a)
  -- 2. def:subset X := A ∪ (B ∖ A), Y := A ∪ B, from 1
  have s2 : A ∪ B \ A ⊆ A ∪ B := ((Parley.Items.Stdlib.Sets.def_subset (X := A ∪ B \ A) (Y := A ∪ B))).mpr s1
  -- 3. proof
  have s3 : ∀ u ∈ A ∪ B, u ∈ A ∪ B \ A := by
    intro u hK2
    -- 3.1. def:union Y := A, Z := B, from K2
    have s3_1 : u ∈ A ∨ u ∈ B := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := A) (Z := B) (u := u))).mp hK2
    -- 3.2. axi:excluded-middle P := u ∈ A
    have s3_2 : u ∈ A ∨ ¬ u ∈ A := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := u ∈ A))
    -- 3.3. cases, from 3.2
    rcases s3_2 with hC3 | hC4
    · skip
      -- 3.3.1. mun:in-union-left Y := A, Z := B ∖ A, from C3
      exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := A) (Z := B \ A) (u := u) hC3)
    · skip
      -- 3.3.2. mun:disjunctive-syllogism-left, from C4, 3.1
      have s3_3_2 : u ∈ B := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := u ∈ A) (Q := u ∈ B) s3_1 hC4)
      -- 3.3.3. def:difference Y := B, Z := A, from C4, 3.3.2
      have s3_3_3 : u ∈ B \ A := ((Parley.Items.Stdlib.Sets.def_difference (Y := B) (Z := A) (u := u))).mpr ⟨s3_3_2, hC4⟩
      -- 3.3.4. mun:in-union-right Y := A, Z := B ∖ A, from 3.3.3
      exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := A) (Z := B \ A) (u := u) s3_3_3)
  -- 4. def:subset X := A ∪ B, Y := A ∪ (B ∖ A), from 3
  have s4 : A ∪ B ⊆ A ∪ B \ A := ((Parley.Items.Stdlib.Sets.def_subset (X := A ∪ B) (Y := A ∪ B \ A))).mpr s3
  -- 5. mun:subset-antisymmetric X := A ∪ (B ∖ A), Y := A ∪ B, from 2, 4
  exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := A ∪ B \ A) (Y := A ∪ B) s2 s4)

end Parley.Proofs.Setmm.SizeOfUnion.UnionSplit
