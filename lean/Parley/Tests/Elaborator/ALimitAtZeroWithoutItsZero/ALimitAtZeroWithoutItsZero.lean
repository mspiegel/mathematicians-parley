module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Limits.PuncturedIntervalReal

/-! Written from tests/elaborator/a-limit-at-zero-without-its-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALimitAtZeroWithoutItsZero.ALimitAtZeroWithoutItsZero

theorem a_limit_at_zero_without_its_zero (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = x + 2) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs (f x - 2) < ε))) := by
  -- 1. proof
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs x ∧ abs x < δ → abs (f x - 2) < ε)) := by
    intro ε
    intro hA1
    -- 1.1. proof
    have s1_1 : ∀ x : ℝ, 0 < abs x ∧ abs x < ε → abs (f x - 2) < ε := by
      intro x
      intro hA2
      -- 1.1.1. instantiate x := x in H2
      have s1_1_1 : f x = x + 2 := by exact (hH2 x)
      -- 1.1.2. mun:abs-difference-lt c := 0, δ := ε, from A2
      have s1_1_2 : 0 - ε < x ∧ x < 0 + ε := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (0 : ℝ)) (δ := ε))).mp (by simpa only [sub_zero] using hA2.2)).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (0 : ℝ)) (δ := ε))).mp (by simpa only [sub_zero] using hA2.2)).2⟩
      -- 1.1.3. inequalities
      have s1_1_3 : 2 - ε < x + 2 := by linarith only [s1_1_2.1]
      -- 1.1.4. transitivity, from 1.1.3, 1.1.1
      have s1_1_4 : 2 - ε < f x := by exact LT.lt.trans_eq s1_1_3 s1_1_1.symm
      -- 1.1.5. inequalities
      have s1_1_5 : x + 2 < 2 + ε := by linarith only [(show x < ε by simpa only [zero_add] using s1_1_2.2)]
      -- 1.1.6. transitivity, from 1.1.1, 1.1.5
      have s1_1_6 : f x < 2 + ε := by exact Eq.trans_lt s1_1_1 s1_1_5
      -- 1.1.7. join 1.1.4, 1.1.6
      have s1_1_7 : 2 - ε < f x ∧ f x < 2 + ε := ⟨s1_1_4, s1_1_6⟩
      -- 1.1.8. mun:abs-difference-lt x := f(x), c := 2, δ := ε, from 1.1.7
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := (2 : ℝ)) (δ := ε))).mpr ⟨s1_1_7.1, s1_1_7.2⟩
    -- 1.2. mun:punctured-interval-real a := 0, δ := ε
    have s1_2 : (Set.Ioo (0 - ε) (0 + ε) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalReal.punctured_interval_real (f := f) (a := (0 : ℝ)) (δ := ε))
    -- 1.3. exhibit, from A1, 1.1, 1.2
    exact ⟨ε, ⟨⟨hA1, s1_2⟩, s1_1⟩⟩
  -- 2. def:limit a := 0, L := 2, from 1
  exact by simpa only [sub_zero] using s1

end Parley.Tests.Elaborator.ALimitAtZeroWithoutItsZero.ALimitAtZeroWithoutItsZero
