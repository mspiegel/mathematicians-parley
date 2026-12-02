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

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.ADirectionEndingTurned

theorem a_direction_ending_turned (a : ℝ) (b : ℝ) (c : ℝ) :
    (a = 0 ∧ b = 0 → c = 0 ↔ a = 0 → b = 0 → c = 0) := by
  -- the theorem. both directions
  constructor
  · skip
    intro hD1
    intro hK1
    have hK1 := hK1.symm
    intro hK2
    have hK2 := hK2.symm
    -- 1. join K1, K2
    have s1 : a = 0 ∧ b = 0 := ⟨hK1.symm, hK2.symm⟩
    -- 2. mun:modus-ponens, from D1, 1
    have s2 : 0 = c := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := a = 0 ∧ b = 0) (Q := 0 = c) (fun h_p => (hD1 h_p).symm) s1)
    exact s2.symm
  · skip
    intro hD2
    intro hK3
    -- 3. mun:modus-ponens, from D2, K3
    have s3 : b = 0 → c = 0 := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := a = 0) (Q := b = 0 → c = 0) hD2 hK3.1)
    -- 4. mun:modus-ponens, from K3, 3
    have s4 : 0 = c := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := b = 0) (Q := 0 = c) (fun h_p => (s3 h_p).symm) hK3.2)
    exact s4.symm

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.ADirectionEndingTurned
