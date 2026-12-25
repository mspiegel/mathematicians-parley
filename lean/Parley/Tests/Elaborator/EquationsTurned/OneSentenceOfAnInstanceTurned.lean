module

public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/equations-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EquationsTurned.OneSentenceOfAnInstanceTurned

theorem one_sentence_of_an_instance_turned {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (h : α → β) (hH3 : Set.MapsTo h A B) (g : β → α) (hH4 : Set.MapsTo g B A) (C : Set β) (hH5 : C ⊆ B) (hH6 : ∀ x ∈ A, h x ∈ C ∧ g (h x) = x) (s : α) (hH7 : s ∈ A) :
    (h s ∈ C ∧ s = g (h s)) := by
  -- 1. instantiate x := s in H6, from H7
  have s1a : h s ∈ C := by exact (hH6 s hH7).1
  have s1b : s = g (h s) := by exact (hH6 s hH7).2.symm
  -- 2. restate 1
  exact ⟨s1a, s1b⟩

end Parley.Tests.Elaborator.EquationsTurned.OneSentenceOfAnInstanceTurned
