module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting

/-! Written from tests/elaborator/a-part-said-with-other-things.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APartSaidWithOtherThings.APartSaidWithOtherThings

theorem a_part_said_with_other_things (K : ℤ) (hH1 : 0 < K) (m : ℤ) (hH2 : 0 < m) (hH3 : ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 K ∧ m = (Y.ncard : ℤ) * s) (hH4 : (Set.Icc (1 : ℤ) K : Set ℤ).Finite) :
    (∃ Z ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), Z.Finite) := by
  -- 1. obtain Y, s from H3
  obtain ⟨Y, s1a, s, s1b, s1c⟩ := hH3
  -- 2. restate 1
  have s2 : Y ⊆ (Set.Icc (1 : ℤ) K : Set ℤ) := by exact s1a
  -- 3. mun:finite-part, from H4, 1
  have s3 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) K : Set ℤ)) (Y := Y) hH4 s1a)
  -- 4. exhibit, from 2, 3
  exact ⟨Y, s2, s3⟩

end Parley.Tests.Elaborator.APartSaidWithOtherThings.APartSaidWithOtherThings
