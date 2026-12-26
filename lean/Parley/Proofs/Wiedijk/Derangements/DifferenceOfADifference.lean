module

public import Batteries.Tactic.Init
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
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.DifferenceOfADifference

lemma difference_of_a_difference {α : Type*} [Nonempty α] (A : Set α) (S : Set α) (hH2 : S ⊆ A) :
    A \ (A \ S) = S := by
  -- 1. proof
  have s1 : ∀ x ∈ A \ (A \ S), x ∈ S := by
    intro x hK1
    by_contra hS1
    -- 1.1. def:difference, from K1
    have s1_1a : x ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := A \ S) (u := x))).mp hK1).1
    have s1_1b : ¬ x ∈ A \ S := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := A \ S) (u := x))).mp hK1).2
    -- 1.2. def:difference, from S1, 1.1
    have s1_2 : x ∈ A \ S := ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := S) (u := x))).mpr ⟨s1_1a, hS1⟩
    exact s1_1b s1_2
  -- 2. proof
  have s2 : ∀ x ∈ S, x ∈ A \ (A \ S) := by
    intro x hK2
    -- 2.1. mun:in-subset, from H2, K2
    have s2_1 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := S) (Y := A) (u := x) hH2 hK2)
    -- 2.2. contradiction
    have s2_2 : ¬ x ∈ A \ S := by
      intro hS2
      -- 2.2.1. def:difference, from S2
      have s2_2_1 : ¬ x ∈ S := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := S) (u := x))).mp hS2).2
      exact s2_2_1 hK2
    -- 2.3. def:difference, from 2.1, 2.2
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := A \ S) (u := x))).mpr ⟨s2_1, s2_2⟩
  -- 3. axi:extensionality, from 1, 2
  exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := A \ (A \ S)) (Y := S) s1 s2)

end Parley.Proofs.Wiedijk.Derangements.DifferenceOfADifference
