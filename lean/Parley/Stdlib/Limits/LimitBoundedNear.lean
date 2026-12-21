module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitBoundedNear

theorem limit_bounded_near (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) :
    (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x) < abs L + 1)) := by
  -- 1. def:limit, from H5
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH5
  -- 2. instantiate ε := 1 in line 1
  have r637_1 : (1 : ℤ) > 0 := by norm_num
  have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < 1) := by exact (s1 (1 : ℝ) (by norm_num))
  -- 3. obtain r from line 2
  obtain ⟨r, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
  -- 4. restate 3
  have s4 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < r → abs (f x - L) < 1 := by exact s3c
  -- 5. proof
  have s5 : ∀ x ∈ D, 0 < abs (x - a) ∧ abs (x - a) < r → abs (f x) < abs L + 1 := by
    intro x hK1
    intro hA1
    -- 5.1. mun:in-subset, from H1, K1
    -- 5.2. instantiate x := x in line 4, from A1, 5.1
    have s5_2 : abs (f x - L) < 1 := by exact (s4 x hA1)
    -- 5.3. algebra
    have s5_3 : f x - L + L = f x := by ring1
    -- 5.4. calculation
    have s5_4 : abs (f x) ≤ abs (f x - L) + abs L := by
      calc abs (f x) = abs (f x - L + L) := congrArg (fun t : ℝ => abs t) s5_3.symm
        _ ≤ abs (f x - L) + abs L := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := f x - L) (b := L))
    -- 5.5. inequalities
    have s5_5 : abs (f x - L) + abs L < abs L + 1 := by linarith only [s5_2]
    -- 5.6. transitivity, from 5.4, 5.5
    exact lt_of_le_of_lt s5_4 s5_5
  -- 6. exhibit, from 3, 5
  exact ⟨r, ⟨s3a, s5⟩⟩

end Parley.Stdlib.Limits.LimitBoundedNear
