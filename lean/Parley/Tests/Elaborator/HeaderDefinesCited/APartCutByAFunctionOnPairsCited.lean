module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.SProd
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunctionOnPairs

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunctionOnPairsCited

theorem a_part_cut_by_a_function_on_pairs_cited (Q : Set (ℤ × ℤ)) (hH1 : Q ⊆ (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ)) :
    (∃ M ∈ 𝒫 Q, M.encard ≤ Q.encard) := by
  set! w : ℤ × ℤ → ℤ := fun z : ℤ × ℤ => 5 * z.1 - 3 * z.2 with hD1
  set! M : Set (ℤ × ℤ) := {z ∈ Q | w z < 0} with hD2
  -- 1. mun:set-builder-subset, from D2
  have s1 : M ⊆ Q := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => w z < 0)) (X := Q))
  -- 2. thm:a-part-cut-by-a-function-on-pairs, from D1, D2, H1
  have s2 : M.encard ≤ Q.encard := by exact (Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunctionOnPairs.a_part_cut_by_a_function_on_pairs (P := Q) hH1 (v := (fun z : ℤ × ℤ => 5 * z.1 - 3 * z.2)) (fun _ _ => rfl))
  -- 3. exhibit, from 1, 2
  exact ⟨M, s1, s2⟩

end Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunctionOnPairsCited
