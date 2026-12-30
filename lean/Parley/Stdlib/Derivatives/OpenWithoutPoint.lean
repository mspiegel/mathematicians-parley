module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.IntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.OpenWithoutPoint

theorem open_without_point (U : Set ℝ) (hH1 : U ⊆ (Set.univ : Set ℝ)) (hH2 : U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U)) (c : ℝ) (hH3 : c ∈ U) :
    (U \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U \ ({c} : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ))) := by
  -- 1. mun:difference-subset
  have s1 : U \ ({c} : Set ℝ) ⊆ U := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := U) (Y := ({c} : Set ℝ)))
  -- 2. mun:subset-transitive, from H1, 1
  have s2 : U \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := U \ ({c} : Set ℝ)) (Y := U) (Z := (Set.univ : Set ℝ)) s1 hH1)
  -- 3. def:open, from H2
  have s3 : ∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U := hH2.2
  -- 4. mun:in-subset, from H1, H3
  -- 5. proof
  have s5 : ∀ x ∈ U \ ({c} : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ) := by
    intro x hK1
    -- 5.1. mun:remove-member u := x, Y := U, a := c, from K1
    have s5_1 : x ∈ U ∧ x ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := U) (a := c) (u := x))).mp hK1).1, by
      have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := U) (a := c) (u := x))).mp hK1).2)
      exact hI⟩
    -- 5.2. mun:in-subset, from H1, 5.1
    -- 5.3. instantiate x := x in line 3, from 5.1
    have s5_3 : ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U := by exact (s3 x s5_1.1)
    -- 5.4. obtain p from line 5.3
    obtain ⟨p, ⟨s5_4a, s5_4b⟩⟩ := s5_3
    -- 5.5. algebra, from 4, 5.1, 5.2
    have s5_5 : c - x ≠ 0 := by intro hyp; exact s5_1.2 (by linear_combination (-1) * hyp)
    -- 5.6. mun:abs-positive x := c − x, from 4, 5.2, 5.5
    have s5_6 : abs (c - x) > 0 := by
      have hI : abs (c - x) > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (c : ℂ) - (x : ℂ)))).mp (by exact_mod_cast s5_5))
      exact hI
    -- 5.7. mun:abs-real x := c − x, from 4, 5.2
    set! m : ℝ := min p (abs (c - x)) with hD6
    -- 5.8. mun:lt-min z := 0, x := p, y := |c − x|, from D6, 5.4, 5.6, 5.7
    have s5_8 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := abs (c - x)))).mpr ⟨s5_4a, s5_6⟩
    -- 5.9. proof
    have s5_9 : ∀ t ∈ (Set.Ioo (x - m) (x + m) : Set ℝ), t ∈ U \ ({c} : Set ℝ) := by
      intro t hK2
      -- 5.9.1. def:open-interval a := x − m, b := x + m, x := t, from K2, 5.2
      have s5_9_1a : x - m < t := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := t) (a := x - m) (b := x + m))).mp hK2).1.2
      have s5_9_1b : t < x + m := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := t) (a := x - m) (b := x + m))).mp hK2).2
      -- 5.9.2. mun:abs-difference-lt x := t, c := x, δ := m, from 5.2, 5.9.1
      have s5_9_2 : abs (t - x) < m := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := t) (c := x) (δ := m))).mpr ⟨s5_9_1a, s5_9_1b⟩
      -- 5.9.3. mun:lt-min z := |t − x|, x := p, y := |c − x|, from D6, 5.7, 5.9.2
      have s5_9_3a : abs (t - x) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (t - x)) (x := p) (y := abs (c - x)))).mp s5_9_2).1
      have s5_9_3b : abs (t - x) < abs (c - x) := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (t - x)) (x := p) (y := abs (c - x)))).mp s5_9_2).2
      -- 5.9.4. mun:interval-member x := t, a := x, δ := p, from 5.2, 5.9.3
      have s5_9_4 : t ∈ (Set.Ioo (x - p) (x + p) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := t) (a := x) (δ := p) s5_9_3a)
      -- 5.9.5. mun:in-subset, from 5.4, 5.9.4
      have s5_9_5 : t ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (x - p) (x + p) : Set ℝ)) (Y := U) (u := t) s5_4b s5_9_4)
      -- 5.9.6. contradiction
      have s5_9_6 : t ≠ c := by
        intro hS1
        -- 5.9.6.1. substitute t = c (S1) into line 5.9.3
        have s5_9_6_1 : abs (c - x) < abs (c - x) := Eq.subst (motive := (fun u : ℝ => abs (u - x) < abs (c - x))) hS1 s5_9_3b
        -- 5.9.6.2. inequalities
        have s5_9_6_2 : ¬ abs (c - x) < abs (c - x) := by linarith
        exact s5_9_6_2 s5_9_6_1
      -- 5.9.7. mun:remove-member u := t, Y := U, a := c, from 5.9.5, 5.9.6
      exact ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := U) (a := c) (u := t))).mpr ⟨s5_9_5, s5_9_6⟩
    -- 5.10. def:subset, from 5.9
    have s5_10 : (Set.Ioo (x - m) (x + m) : Set ℝ) ⊆ U \ ({c} : Set ℝ) := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (x - m) (x + m) : Set ℝ)) (Y := U \ ({c} : Set ℝ)))).mpr s5_9
    -- 5.11. exhibit, from 5.8, 5.10
    exact ⟨m, ⟨s5_8, s5_10⟩⟩
  -- 6. def:open U := U ∖ {c}, from 2, 5
  exact ⟨s2, s5⟩

end Parley.Stdlib.Derivatives.OpenWithoutPoint
