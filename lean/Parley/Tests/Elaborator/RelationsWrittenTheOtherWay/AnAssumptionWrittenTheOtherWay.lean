module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnAssumptionWrittenTheOtherWay

theorem an_assumption_written_the_other_way (a : ℝ) (b : ℝ) :
    ((a = 0 → b = 0) → b ≠ 0 → a ≠ 0) := by
  -- the theorem. proof
  intro hK1
  intro hK2
  have hK2 := Ne.symm hK2
  intro h_hS
  have hS : 0 = a := h_hS.symm
  -- 1. mun:modus-ponens, from K1, S
  have s1 : 0 = b := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := a = 0) (Q := 0 = b) (fun h_p => (hK1 h_p).symm) hS.symm)
  -- 2. restate K2
  have s2 : 0 ≠ b := by exact hK2
  exact s2 s1

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnAssumptionWrittenTheOtherWay
