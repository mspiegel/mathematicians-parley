module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/triangle-inequality.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.TriangleInequality.AbsBounds

lemma abs_bounds (x : ℝ) :
    x ≤ abs x ∧ -x ≤ abs x := by
  -- 1. mun:nonneg-or-neg
  have s1 : x ≥ 0 ∨ x < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := x))
  -- 2. cases, from 1
  have s2a_all : x ≤ abs x ∧ -x ≤ abs x := by
    rcases s1 with hC1 | hC2
    · skip
      -- 2.1. def:abs, from C1
      have s2_1 : abs x = x := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := x)) hC1
      -- 2.2. inequalities
      have s2_2 : x ≤ abs x := by linarith only [s2_1]
      -- 2.3. inequalities
      have s2_3 : -x ≤ 0 := by linarith only [hC1]
      -- 2.4. transitivity, from 2.3, C1, 2.1
      have s2_4 : -x ≤ abs x := by exact LE.le.trans_eq (le_trans s2_3 hC1) s2_1.symm
      -- 2.5. join 2.2, 2.4
      have s2_5a : x ≤ abs x := s2_2
      have s2_5b : -x ≤ abs x := s2_4
      exact ⟨s2_5a, s2_5b⟩
    · skip
      -- 2.6. def:abs, from C2
      have s2_6 : abs x = -x := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := x)) hC2
      -- 2.7. inequalities
      have s2_7 : -x ≤ abs x := by linarith only [s2_6]
      -- 2.8. inequalities
      have s2_8 : 0 < -x := by linarith only [hC2]
      -- 2.9. transitivity, from C2, 2.8, 2.6
      have s2_9 : x < abs x := by exact LT.lt.trans_eq (lt_trans hC2 s2_8) s2_6.symm
      -- 2.10. inequalities
      have s2_10 : x ≤ abs x := by linarith only [s2_9]
      -- 2.11. join 2.7, 2.10
      have s2_11a : x ≤ abs x := s2_10
      have s2_11b : -x ≤ abs x := s2_7
      exact ⟨s2_11a, s2_11b⟩
  obtain ⟨s2a, s2b⟩ := s2a_all
  exact ⟨s2a, s2b⟩

end Parley.Proofs.Wiedijk.TriangleInequality.AbsBounds
