module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-define-named-again-below.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineNamedAgainBelow.ADefineNamedAgainBelow

theorem a_define_named_again_below (n : ℤ) (hH1 : 0 < n) :
    (∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) n : Set ℤ), (Y.ncard : ℤ) = ({x ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | 2 * x > n}.ncard : ℤ)) := by
  set! S : ℤ := ({x ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | 2 * x > n}.ncard : ℤ) with hD1
  change (∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) n : Set ℤ), (Y.ncard : ℤ) = S)
  set! J : Set ℤ := {x ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | 2 * x > n} with hD2
  have hD2_finite : J.Finite := by rw [hD2]; exact (Set.finite_Icc _ _).subset (fun _ hyp => hyp.1)
  -- 1. mun:set-builder-subset, from D2
  have s1 : J ⊆ (Set.Icc (1 : ℤ) n : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : ℤ => n < 2 * x)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)))
  -- 2. calculation
  have s2 : (J.ncard : ℤ) = S := by
    calc (J.ncard : ℤ) = ({x ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | 2 * x > n}.ncard : ℤ) := by simp (disch := omega) only [hD2]
      _ = S := by simp (disch := omega) only [hD1]
  -- 3. exhibit, from 1, 2
  exact ⟨J, s1, s2⟩

end Parley.Tests.Elaborator.ADefineNamedAgainBelow.ADefineNamedAgainBelow
