module

public import Functions
public import Groups
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/stdlib/groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Groups.APermutationRead

theorem a_permutation_read {α : Type*} [Nonempty α] (X : Set α) (σ : α → α) (hH2 : σ ∈ LeanBridges.Functions.permutations X) :
    (Set.MapsTo σ X X ∧ Set.InjOn σ X ∧ Set.SurjOn σ X X) := by
  -- 1. def:permutation f := σ, from H2
  exact ((Parley.Items.Stdlib.Groups.def_permutation (X := X) (f := σ))).mp (LeanBridges.Groups.permutation_held hH2)

end Parley.Tests.Stdlib.Groups.APermutationRead
