module

public import Functions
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/equations-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EquationsTurned.ASentenceLeanWritesAsTwo

theorem a_sentence_lean_writes_as_two {α : Type*} [Nonempty α] (A : Set α) (F : Set (α → α)) (hH2 : F ⊆ LeanBridges.Functions.functions_from A A) (hH3 : ∀ g ∈ F, g ∈ LeanBridges.Functions.functions_from A A ∧ Set.MapsTo g A A ∧ Set.InjOn g A) (h : α → α) (hH4 : h ∈ F) :
    (Set.MapsTo h A A ∧ Set.InjOn h A) := by
  -- 1. instantiate g := h in H3, from H4
  have s1a : h ∈ LeanBridges.Functions.functions_from A A := by exact (hH3 h hH4).1
  have s1b : Set.MapsTo h A A ∧ Set.InjOn h A := by exact (hH3 h hH4).2
  -- 2. restate 1
  exact s1b

end Parley.Tests.Elaborator.EquationsTurned.ASentenceLeanWritesAsTwo
