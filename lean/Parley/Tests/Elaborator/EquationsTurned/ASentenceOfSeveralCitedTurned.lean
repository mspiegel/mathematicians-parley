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
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.EquationsTurned.AMapWithAValue

/-! Written from tests/elaborator/equations-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EquationsTurned.ASentenceOfSeveralCitedTurned

theorem a_sentence_of_several_cited_turned {α : Type*} [Nonempty α] (A : Set α) (c : α) (hH2 : c ∈ A) (g : α → α) (hH3 : Set.MapsTo g A A) (hH4 : g c = c) :
    c = g c := by
  -- 1. thm:a-map-with-a-value a := c, f := g, from H2, H4
  have s1a : Set.MapsTo g A A := by exact (Parley.Tests.Elaborator.EquationsTurned.AMapWithAValue.a_map_with_a_value (A := A) (a := c) hH2 (f := g) hH3 hH4).1
  have s1b : c = g c := by exact (Parley.Tests.Elaborator.EquationsTurned.AMapWithAValue.a_map_with_a_value (A := A) (a := c) hH2 (f := g) hH3 hH4).2.symm
  -- 2. restate 1
  exact s1b

end Parley.Tests.Elaborator.EquationsTurned.ASentenceOfSeveralCitedTurned
