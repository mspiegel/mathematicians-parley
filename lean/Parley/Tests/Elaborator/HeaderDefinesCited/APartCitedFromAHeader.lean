module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunction

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.APartCitedFromAHeader

theorem a_part_cited_from_a_header (Y : Set ℤ) (hH1 : Y ⊆ (Set.univ : Set ℤ)) (w : ℤ → ℤ) (hD1 : ∀ y : ℤ, y ∈ Y → w y = 5 * y) :
    {z ∈ Y | w z < 0}.encard ≤ Y.encard := by
  set! M : Set ℤ := {z ∈ Y | w z < 0} with hD2
  change M.encard ≤ Y.encard
  -- 1. thm:a-part-cut-by-a-function, from D1, D2, H1
  exact (Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunction.a_part_cut_by_a_function (X := Y) hH1 (v := w) hD1)

end Parley.Tests.Elaborator.HeaderDefinesCited.APartCitedFromAHeader
