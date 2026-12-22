module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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

/-! Written from proofs/hammack/linear-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.LinearLimit.LinearLimit

theorem linear_limit (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = 8 * x - 3) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (5 - δ) (5 + δ) : Set ℝ) \ ({(5 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 5) ∧ abs (x - 5) < δ → abs (f x - 37) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (5 - δ) (5 + δ) : Set ℝ) \ ({(5 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 5) ∧ abs (x - 5) < δ → abs (f x - 37) < ε)) := by
    intro ε
    intro hA1
    -- 1. inequalities
    have s1 : ε / 8 > 0 := by linarith only [hA1]
    -- 2. proof
    have s2 : ∀ x : ℝ, 0 < abs (x - 5) ∧ abs (x - 5) < ε / 8 → abs (f x - 37) < ε := by
      intro x
      intro hA2
      -- 2.1. instantiate x := x in H2
      have s2_1 : f x = 8 * x - 3 := by exact (hH2 x)
      -- 2.2. mun:abs-difference-lt c := 5, δ := ε/8, from A2
      have s2_2 : 5 - ε / 8 < x ∧ x < 5 + ε / 8 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (5 : ℝ)) (δ := ε / 8))).mp hA2.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (5 : ℝ)) (δ := ε / 8))).mp hA2.2).2⟩
      -- 2.3. inequalities
      have s2_3 : 37 - ε < 8 * x - 3 := by linarith only [s2_2.1]
      -- 2.4. transitivity, from 2.3, 2.1
      have s2_4 : 37 - ε < f x := by exact LT.lt.trans_eq s2_3 s2_1.symm
      -- 2.5. inequalities
      have s2_5 : 8 * x - 3 < 37 + ε := by linarith only [s2_2.2]
      -- 2.6. transitivity, from 2.1, 2.5
      have s2_6 : f x < 37 + ε := by exact Eq.trans_lt s2_1 s2_5
      -- 2.7. join 2.4, 2.6
      have s2_7 : 37 - ε < f x ∧ f x < 37 + ε := ⟨s2_4, s2_6⟩
      -- 2.8. mun:abs-difference-lt x := f(x), c := 37, δ := ε, from 2.7
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := (37 : ℝ)) (δ := ε))).mpr ⟨s2_7.1, s2_7.2⟩
    -- 3. mun:punctured-interval-real a := 5, δ := ε/8
    have s3 : (Set.Ioo (5 - ε / 8) (5 + ε / 8) : Set ℝ) \ ({(5 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalReal.punctured_interval_real (f := f) (a := (5 : ℝ)) (δ := ε / 8))
    -- 4. exhibit, from 1, 2, 3
    exact ⟨ε / 8, ⟨⟨s1, s3⟩, s2⟩⟩
  -- the suffices line. def:limit a := 5, L := 37, from G
  exact hG

end Parley.Proofs.Hammack.LinearLimit.LinearLimit
