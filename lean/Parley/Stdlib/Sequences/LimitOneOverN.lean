module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Parley.Items.Stdlib.Sequences

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitOneOverN

theorem limit_one_over_n :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - 0) < ε))) := by
  -- 1. proof
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (1 / (n : ℝ)) < ε)) := by
    intro ε
    intro hA1
    -- 1.1. obtain N: thm:archimedean x := ε, from A1
    obtain ⟨N, s1_1a, s1_1b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean (x := ε) hA1)
    -- 1.2. proof
    have s1_2 : ∀ n : ℤ, 0 < n → n ≥ N → abs (1 / (n : ℝ)) < ε := by
      intro n hK2
      intro hA2
      -- 1.2.1. mun:reciprocal-order x := N, y := n, from A2
      have r1608_1 : N > 0 := by linarith only [s1_1a]
      have r1608_2 : n > 0 := by linarith only [hK2]
      have s1_2_1 : 1 / (n : ℚ) ≤ 1 / (N : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (N : ℚ)) (by exact_mod_cast r1608_1) (y := (n : ℚ)) (by exact_mod_cast r1608_2))).mp (by exact_mod_cast ge_iff_le.mp hA2)
      -- 1.2.2. transitivity, from 1.2.1, 1.1
      have s1_2_2 : 1 / (n : ℝ) < ε := by exact lt_of_le_of_lt (show 1 / (n : ℝ) ≤ 1 / (N : ℝ) by have hyp := (Rat.cast_le (K := ℝ)).mpr s1_2_1; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at hyp; exact hyp) s1_1b
      -- 1.2.3. mun:reciprocal-positive x := n
      have r1616_1 : n > 0 := by linarith only [hK2]
      have s1_2_3 : 1 / (n : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (n : ℚ)) (by exact_mod_cast r1616_1))
      -- 1.2.4. inequalities
      have s1_2_4 : 1 / (n : ℚ) ≥ 0 := by linarith only [s1_2_3]
      -- 1.2.5. substitute
      have c1 : 1 / (n : ℚ) = abs (1 / (n : ℚ)) := by exact ((Parley.Items.Stdlib.Numbers.def_abs_1 (x := 1 / (n : ℚ))) s1_2_4).symm
      have row1 : abs (1 / (n : ℝ)) < ε := by
        have e_w : 1 / (n : ℝ) = abs (1 / (n : ℝ)) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) c1; push_cast at hyp; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => t < ε)) e_w s1_2_2
      exact row1
    -- 1.3. exhibit, from 1.2
    exact ⟨N, s1_1a, s1_2⟩
  -- 2. D1 x := (n ∈ ℕ ↦ 1/n), L := 0, from 1
  exact by simpa only [sub_zero] using s1

end Parley.Stdlib.Sequences.LimitOneOverN
