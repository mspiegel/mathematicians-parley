module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-set-given-at-each-number.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASetGivenAtEachNumber.ASetGivenAtEachNumber

theorem a_set_given_at_each_number (x : ℤ) (hH1 : 0 < x) (A : ℤ → Set ℤ) (hD1 : ∀ j : ℤ, 0 ≤ j → A j = {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | m ≤ 3 + j}) :
    (∀ j : ℤ, 0 ≤ j → (∀ m ∈ A (j + 1), m ∈ Finset.Icc (1 : ℤ) x ∧ m ≤ 3 + (j + 1))) := by
  -- 1. proof
  intro j hK1
  intro m hK2
  -- 1.1. def:set-builder u := m, from D1, K2
  exact ⟨by
    have hI : m ∈ Finset.Icc (1 : ℤ) x := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => m ≤ 3 + (j + 1))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mp (by (have hyp := hK2; rw [hD1 (j + 1) (add_nonneg (hK1) (by norm_num))] at hyp; exact hyp))).1); simp only [Finset.mem_Icc]; exact hyp)
    exact hI, by
    have hI : m ≤ 3 + (j + 1) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => m ≤ 3 + (j + 1))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mp (by (have hyp := hK2; rw [hD1 (j + 1) (add_nonneg (hK1) (by norm_num))] at hyp; exact hyp))).2)
    exact hI⟩

end Parley.Tests.Elaborator.ASetGivenAtEachNumber.ASetGivenAtEachNumber
