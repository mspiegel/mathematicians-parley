module

public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.ChangingSignPermutes

lemma changing_sign_permutes (t : ℤ → ℤ) (hH2 : ∀ m : ℤ, t m = -m) :
    LeanBridges.Functions.heldTo t (Set.univ : Set ℤ) ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ) := by
  -- 1. proof
  have s1 : ∀ m : ℤ, ∀ n : ℤ, t m = t n → m = n := by
    intro m
    intro n
    intro hK3
    -- 1.1. instantiate m := m in H2
    have s1_1 : t m = -m := by exact (hH2 m)
    -- 1.2. instantiate m := n in H2
    have s1_2 : t n = -n := by exact (hH2 n)
    -- 1.3. algebra, from K3, 1.1, 1.2
    linear_combination (-1) * hK3 + s1_1 + (-1) * s1_2
  -- 2. def:one-to-one f := t, from H1, 1
  have s2 : Set.MapsTo t (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.InjOn t (Set.univ : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := t) (Set.mapsTo_univ _ _))).mpr ⟨Set.mapsTo_univ _ _, by simpa only [Set.mem_univ, forall_const] using s1⟩
  -- 3. proof
  have s3 : ∀ k : ℤ, ∃ m : ℤ, k = t m := by
    intro k
    -- 3.1. instantiate m := −k in H2
    have s3_1 : t (-k) = -(-k) := by exact (hH2 (-k))
    -- 3.2. algebra, from 3.1
    have s3_2 : k = t (-k) := by linear_combination (-1) * s3_1
    -- 3.3. exhibit, from 3.2
    exact ⟨-k, s3_2⟩
  -- 4. def:onto f := t, from H1, 3
  have s4 : Set.MapsTo t (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.SurjOn t (Set.univ : Set ℤ) (Set.univ : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_onto (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := t) (Set.mapsTo_univ _ _))).mpr ⟨Set.mapsTo_univ _ _, by simpa only [Set.mem_univ, forall_const, true_and] using s3⟩
  -- 5. def:one-to-one-onto f := t, from 2, 4
  have s5 : Set.MapsTo t (Set.univ : Set ℤ) (Set.univ : Set ℤ) ∧ Set.InjOn t (Set.univ : Set ℤ) ∧ Set.SurjOn t (Set.univ : Set ℤ) (Set.univ : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (f := t) (Set.mapsTo_univ _ _))).mpr ⟨s2, s4⟩
  -- 6. def:permutation f := t, from 5
  exact ((Parley.Items.Stdlib.Groups.def_permutation (X := (Set.univ : Set ℤ)) (f := t))).mpr s5

end Parley.Proofs.Annals.UnitConjecture.ChangingSignPermutes
