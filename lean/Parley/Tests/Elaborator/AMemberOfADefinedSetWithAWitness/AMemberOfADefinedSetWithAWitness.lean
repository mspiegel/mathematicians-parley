module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-member-of-a-defined-set-with-a-witness.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMemberOfADefinedSetWithAWitness.AMemberOfADefinedSetWithAWitness

theorem a_member_of_a_defined_set_with_a_witness (x : ℤ) (hH1 : 0 < x) (K : ℤ) (hH2 : 0 < K) (A : ℤ → Set ℤ) (hD1 : ∀ j : ℤ, 0 ≤ j → A j = {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) (j : ℤ) (hH3 : 0 ≤ j) (m : ℤ) (hH4 : m ∈ Finset.Icc (1 : ℤ) x) (hH5 : ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m)) :
    m ∈ A j := by
  -- 1. def:set-builder u := m, from D1, H4, H5
  rw [hD1 _ hH3]
  exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using hH4, hH5⟩

end Parley.Tests.Elaborator.AMemberOfADefinedSetWithAWitness.AMemberOfADefinedSetWithAWitness
