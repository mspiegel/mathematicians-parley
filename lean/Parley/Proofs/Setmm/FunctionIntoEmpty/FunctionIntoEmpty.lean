module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions

/-! Written from proofs/setmm/function-into-empty.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.FunctionIntoEmpty.FunctionIntoEmpty

theorem function_into_empty {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (F : α → β) (hH3 : A = ∅) :
    Set.MapsTo F A ∅ := by
  -- the theorem. proof
  have hG : ∀ x ∈ A, F x ∈ (∅ : Set β) := by
    intro x hK1
    -- 1. substitute A = ∅ (H3) into K1
    have s1 : x ∈ (∅ : Set α) := Eq.subst (motive := (fun t : Set α => x ∈ t)) hH3 hK1
    -- 2. inspection
    have s2 : ¬ x ∈ (∅ : Set α) := Set.notMem_empty _
    exact absurd s1 s2
  -- the suffices line. mun:function-into, from G
  exact (Parley.Items.Stdlib.Functions.mun_function_into (E := F) (X := A) (Y := ∅) hG)

end Parley.Proofs.Setmm.FunctionIntoEmpty.FunctionIntoEmpty
