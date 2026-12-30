module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood

theorem inside_interval_neighbourhood (a : ℝ) (b : ℝ) (c : ℝ) (hH3 : c ∈ (Set.Ioo a b : Set ℝ)) :
    (∃ r : ℝ, r > 0 ∧ (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by
  -- 1. def:open-interval x := c, from H3
  have s1a : a < c := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := c) (a := a) (b := b))).mp hH3).1.2
  have s1b : c < b := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := c) (a := a) (b := b))).mp hH3).2
  set! r : ℝ := min (c - a) (b - c) with hD6
  -- 2. inequalities
  have s2 : 0 < c - a := by linarith only [s1a]
  -- 3. inequalities
  have s3 : 0 < b - c := by linarith only [s1b]
  -- 4. mun:lt-min z := 0, x := c − a, y := b − c, from D6, 2, 3
  have s4 : 0 < r := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := c - a) (y := b - c))).mpr ⟨s2, s3⟩
  -- 5. proof
  have s5 : ∀ x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ), x ∈ (Set.Ioo a b : Set ℝ) := by
    intro x hK1
    -- 5.1. def:open-interval a := c − r, b := c + r, from K1
    have s5_1a : c - r < x := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c - r) (b := c + r))).mp hK1).1.2
    have s5_1b : x < c + r := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c - r) (b := c + r))).mp hK1).2
    -- 5.2. mun:abs-difference-lt δ := r, from 5.1
    have s5_2 : abs (x - c) < r := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := r))).mpr ⟨s5_1a, s5_1b⟩
    -- 5.3. mun:lt-min z := |x − c|, x := c − a, y := b − c, from D6, 5.2
    have s5_3a : abs (x - c) < c - a := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := c - a) (y := b - c))).mp s5_2).1
    have s5_3b : abs (x - c) < b - c := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := c - a) (y := b - c))).mp s5_2).2
    -- 5.4. mun:abs-difference-lt δ := c − a, from 5.3
    have s5_4 : c - (c - a) < x ∧ x < c + (c - a) := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := c - a))).mp s5_3a).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := c - a))).mp s5_3a).2⟩
    -- 5.5. mun:abs-difference-lt δ := b − c, from 5.3
    have s5_5 : c - (b - c) < x ∧ x < c + (b - c) := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := b - c))).mp s5_3b).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := b - c))).mp s5_3b).2⟩
    -- 5.6. substitute
    have s5_6 : a < x := by
      have c1 : c - (c - a) = a := by ring1
      have row1 : a < x := Eq.subst (motive := (fun t : ℝ => t < x)) c1 s5_4.1
      exact row1
    -- 5.7. substitute
    have s5_7 : x < b := by
      have c1 : c + (b - c) = b := by ring1
      have row1 : x < b := Eq.subst (motive := (fun t : ℝ => x < t)) c1 s5_5.2
      exact row1
    -- 5.8. def:open-interval, from 5.6, 5.7
    exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a) (b := b))).mpr ⟨⟨by trivial, s5_6⟩, s5_7⟩
  -- 6. def:subset, from 5
  have s6 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)))).mpr s5
  -- 7. exhibit, from 4, 6
  exact ⟨r, ⟨s4, s6⟩⟩

end Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood
