module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/notations/calculus.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Calculus.OneOverNDoesNotTendToOne

theorem one_over_n_does_not_tend_to_one :
    ¬ Filter.Tendsto (fun n : ℤ => (1 / (n : ℝ) : ℝ)) Filter.atTop (nhds 1) := by
  -- 1. contradiction
  intro hS
  -- 1.1. def:tends-to L := 1, from S
  have s1_1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (1 / (n : ℝ) - 1) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := (fun n : ℤ => 1 / (n : ℝ))) (L := (1 : ℝ)))).mp hS
  -- 1.2. instantiate ε := 1/2 in line 1.1
  have r142_1 : (0 : ℚ) < 1 / 2 := by norm_num
  have s1_2 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (1 / (n : ℚ) - 1) < 1 / 2) := by
    have hI : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (1 / (n : ℚ) - 1) < 1 / 2) := by (have h := ((s1_1 (1 / 2 : ℝ) (by norm_num))); rify; exact_mod_cast h)
    exact hI
  -- 1.3. obtain N from line 1.2
  obtain ⟨N, s1_3a, s1_3b⟩ := s1_2
  -- 1.4. instantiate n := N + 1 in line 1.3
  have r149_1 : N + 1 ≥ N := by linarith
  have s1_4 : abs (1 / ((N : ℚ) + 1) - 1) < 1 / 2 := by (have h := (s1_3b (N + 1) (add_pos (s1_3a) (by norm_num)) r149_1); push_cast at h ⊢; exact h)
  -- 1.5. inequalities, from 1.3
  have s1_5 : N + 1 > 0 := by linarith only [s1_3a]
  -- 1.6. mun:abs-difference-lt x := 1/(N + 1), c := 1, δ := 1/2, from 1.4
  have s1_6 : 1 - 1 / 2 < 1 / ((N : ℚ) + 1) ∧ 1 / ((N : ℚ) + 1) < 1 + 1 / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := 1 / ((N : ℚ) + 1)) (c := (1 : ℚ)) (δ := (1 / 2 : ℚ)))).mp s1_4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := 1 / ((N : ℚ) + 1)) (c := (1 : ℚ)) (δ := (1 / 2 : ℚ)))).mp s1_4).2⟩
  -- 1.7. inequalities, from 1.3
  have s1_7 : 2 ≤ N + 1 := by linarith only [s1_3a]
  -- 1.8. mun:reciprocal-order x := 2, y := N + 1, from 1.7
  have r162_1 : N + 1 > 0 := by exact s1_5
  have s1_8 : 1 / ((N : ℚ) + 1) ≤ 1 / 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (2 : ℚ)) (by norm_num) (y := (N : ℚ) + 1) (by exact_mod_cast r162_1))).mp (by exact_mod_cast s1_7)
  -- 1.9. inequalities, from 1.6
  have s1_9 : ¬ 1 / ((N : ℚ) + 1) ≤ 1 / 2 := by linarith only [s1_6.1]
  exact s1_9 s1_8

end Parley.Tests.Notations.Calculus.OneOverNDoesNotTendToOne
