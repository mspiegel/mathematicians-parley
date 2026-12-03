module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/two-x-minus-seven-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.TwoXMinusSevenLimit.TwoXMinusSevenLimit

theorem two_x_minus_seven_limit (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = 2 * x - 7) :
    Filter.Tendsto f (nhdsWithin 8 ((Set.univ : Set ℝ) \ {8})) (nhds 9) := by
  -- 1. proof
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ 8 ∧ abs (x - 8) < δ → abs (f x - 9) < ε)) := by
    intro ε
    intro hA1
    -- 1.1. inequalities
    have s1_1 : ε / 2 > 0 := by linarith only [hA1]
    -- 1.2. proof
    have s1_2 : ∀ x : ℝ, x ≠ 8 ∧ abs (x - 8) < ε / 2 → abs (f x - 9) < ε := by
      intro x
      intro hA2
      -- 1.2.1. instantiate x := x in H2
      have s1_2_1 : f x = 2 * x - 7 := by exact (hH2 x)
      -- 1.2.2. mun:abs-difference-lt c := 8, δ := ε/2, from A2
      have s1_2_2 : 8 - ε / 2 < x ∧ x < 8 + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (8 : ℝ)) (δ := ε / 2))).mp hA2.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (8 : ℝ)) (δ := ε / 2))).mp hA2.2).2⟩
      -- 1.2.3. inequalities
      have s1_2_3 : 9 - ε < 2 * x - 7 := by linarith only [s1_2_2.1]
      -- 1.2.4. transitivity, from 1.2.3, 1.2.1
      have s1_2_4 : 9 - ε < f x := by exact LT.lt.trans_eq s1_2_3 s1_2_1.symm
      -- 1.2.5. inequalities
      have s1_2_5 : 2 * x - 7 < 9 + ε := by linarith only [s1_2_2.2]
      -- 1.2.6. transitivity, from 1.2.1, 1.2.5
      have s1_2_6 : f x < 9 + ε := by exact Eq.trans_lt s1_2_1 s1_2_5
      -- 1.2.7. join 1.2.4, 1.2.6
      have s1_2_7 : 9 - ε < f x ∧ f x < 9 + ε := ⟨s1_2_4, s1_2_6⟩
      -- 1.2.8. mun:abs-difference-lt x := f(x), c := 9, δ := ε, from 1.2.7
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := (9 : ℝ)) (δ := ε))).mpr ⟨s1_2_7.1, s1_2_7.2⟩
    -- 1.3. exhibit, from 1.1, 1.2
    exact ⟨ε / 2, ⟨s1_1, s1_2⟩⟩
  -- 2. def:limit-at D := ℝ, c := 8, L := 9, from 1
  have r62_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  exact ((Parley.Items.Stdlib.Calculus.def_limit_at (f := f) (D := (Set.univ : Set ℝ)) r62_1 (c := (8 : ℝ)) (L := (9 : ℝ)))).mpr (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s1)

end Parley.Proofs.Hammack.TwoXMinusSevenLimit.TwoXMinusSevenLimit
