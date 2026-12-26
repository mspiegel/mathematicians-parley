module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-set-binding-the-letter-its-members-are-given-by.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASetBindingTheLetterItsMembersAreGivenBy.ASetBindingTheLetterItsMembersAreGivenByRestated

theorem a_set_binding_the_letter_its_members_are_given_by_restated (x : ℤ) (hH1 : 0 < x) (A : Set ℤ) (hH2 : A ⊆ (Set.univ : Set ℤ)) (hH3 : ∀ m ∈ A, m ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | (2 : ℤ) ∣ m}) :
    A ⊆ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | (2 : ℤ) ∣ m} := by
  -- 1. restate H3
  have s1 : ∀ m ∈ A, m ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | (2 : ℤ) ∣ m} := by exact hH3
  -- 2. def:subset, from 1
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := A) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | (2 : ℤ) ∣ m}))).mpr s1

end Parley.Tests.Elaborator.ASetBindingTheLetterItsMembersAreGivenBy.ASetBindingTheLetterItsMembersAreGivenByRestated
