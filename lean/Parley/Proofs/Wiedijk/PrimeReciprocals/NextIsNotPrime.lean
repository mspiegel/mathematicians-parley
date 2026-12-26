module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsNotPrime

lemma next_is_not_prime (n : ℤ) (hH1 : 0 < n) (hH2 : ¬ Nat.Prime (n + 1).toNat) :
    (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by
  -- 1. proof
  have s1 : ∀ u ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, u ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} := by
    intro u hK1
    -- 1.1. def:set-builder, from K1
    have s1_1 : u ∈ Finset.Icc (1 : ℤ) (n + 1) ∧ Nat.Prime u.toNat := ⟨by
      have hI : u ∈ Finset.Icc (1 : ℤ) (n + 1) := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := u))).mp hK1).1); simp only [Finset.mem_Icc]; exact hyp)
      exact hI, by
      have hI : Nat.Prime u.toNat := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := u))).mp hK1).2)
      exact hI⟩
    -- 1.2. def:range, from 1.1
    have s1_2 : 0 < u ∧ u ≤ n + 1 := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := u) (n := n + 1))).mp s1_1.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := u) (n := n + 1))).mp s1_1.1).2⟩
    -- 1.3. mun:le-cases, from 1.2
    have s1_3 : u < n + 1 ∨ u = n + 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := u) (y := n + 1))).mp s1_2.2
    -- 1.4. cases, from 1.3
    rcases s1_3 with hC1 | hC2
    · skip
      -- 1.4.1. mun:integer-step, from C1, 1.2
      have s1_4_1 : u + 1 ≤ n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := u) (n := n + 1) hC1)
      -- 1.4.2. inequalities
      have r257_1 : 0 < u := by exact s1_2.1
      have s1_4_2 : u ≤ n := by linarith only [s1_4_1]
      -- 1.4.3. def:range, from 1.2, 1.4.2
      have s1_4_3 : u ∈ Finset.Icc (1 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range (k := u) (n := n))).mpr ⟨s1_2.1, s1_4_2⟩
      -- 1.4.4. def:set-builder, from 1.1, 1.4.3
      exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := u))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1_4_3, s1_1.2⟩
    · skip
      -- 1.4.5. substitute u = n + 1 (C2) into line 1.1
      have s1_4_5 : Nat.Prime (n + 1).toNat := Eq.subst (motive := (fun t : ℤ => Nat.Prime t.toNat)) hC2 s1_1.2
      exact absurd s1_4_5 hH2
  -- 2. proof
  have s2 : ∀ u ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, u ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} := by
    intro u hK2
    -- 2.1. def:set-builder, from K2
    have s2_1 : u ∈ Finset.Icc (1 : ℤ) n ∧ Nat.Prime u.toNat := ⟨by
      have hI : u ∈ Finset.Icc (1 : ℤ) n := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := u))).mp hK2).1); simp only [Finset.mem_Icc]; exact hyp)
      exact hI, by
      have hI : Nat.Prime u.toNat := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := u))).mp hK2).2)
      exact hI⟩
    -- 2.2. mun:range-extended, from 2.1
    have s2_2 : u ∈ Finset.Icc (1 : ℤ) (n + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (1 : ℤ)) (b := n) (k := u) s2_1.1)
    -- 2.3. def:set-builder, from 2.1, 2.2
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := u))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s2_2, s2_1.2⟩
  -- 3. def:subset, from 1
  have s3 : {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} ⊆ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} := ((Parley.Items.Stdlib.Sets.def_subset (X := {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}) (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}))).mpr s1
  -- 4. def:subset, from 2
  have s4 : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ⊆ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} := ((Parley.Items.Stdlib.Sets.def_subset (X := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (Y := {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}))).mpr s2
  -- 5. mun:subset-antisymmetric, from 3, 4
  have s5 : {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} = {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} := by exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}) (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) s3 s4)
  -- 6. calculation
  calc (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := rfl
    _ = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := congrArg (fun t : Set ℤ => ∑ᶠ p ∈ t, (1 / (p : ℚ) : ℚ)) s5
    _ = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := rfl

end Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsNotPrime
