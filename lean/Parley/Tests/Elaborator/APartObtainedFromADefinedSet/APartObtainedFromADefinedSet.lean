module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-part-obtained-from-a-defined-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APartObtainedFromADefinedSet.APartObtainedFromADefinedSet

theorem a_part_obtained_from_a_defined_set {α : Type*} [Nonempty α] (J : Set α) (hH2 : J.Finite) (d : ℤ) (hH3 : d ∈ {k : ℤ | 0 < k ∧ (∃ F ∈ 𝒫 J, k = (F.ncard : ℤ) + 1)}) :
    (∃ F ∈ 𝒫 J, d = (F.ncard : ℤ) + 1) := by
  set! S : Set ℤ := {k : ℤ | 0 < k ∧ (∃ F ∈ 𝒫 J, k = (F.ncard : ℤ) + 1)} with hD1
  -- 1. restate D1, H3
  have s1 : d ∈ S := by exact hH3
  -- 2. obtain F: def:set-builder u := d, from D1, 1
  obtain ⟨_, F, s2a, s2b⟩ := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => ∃ F ∈ 𝒫 J, k = (F.ncard : ℤ) + 1)) (X := {n : ℤ | 0 < n}) (u := d))).mp hH3
  -- 3. exhibit, from 2
  exact ⟨F, s2a, s2b⟩

end Parley.Tests.Elaborator.APartObtainedFromADefinedSet.APartObtainedFromADefinedSet
