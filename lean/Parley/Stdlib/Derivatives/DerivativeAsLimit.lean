module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeAsLimit

theorem derivative_as_limit (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : c ∈ D) (L : ℝ) (q : ℝ → ℝ) (hH6 : Set.MapsTo q (D \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (hH7 : ∀ x ∈ D \ ({c} : Set ℝ), q x = (f x - f c) / (x - c)) :
    ((∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε)))) := by
  have r151_1 : ∀ x ∈ D \ ({c} : Set ℝ), x ≠ c := by
    intro x h_x
    have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp h_x).2)
    exact hI
  -- 1. mun:function-domain, from H6
  have s1 : D \ ({c} : Set ℝ) = D \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D \ ({c} : Set ℝ)) (f := q) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:function-domain, from H2
  have s2 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. both directions
  constructor
  · skip
    intro hA1
    -- 3.1. D1, from A1
    have s3_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hA1
    -- 3.2. proof
    have s3_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε)) := by
      intro ε
      intro hA2
      -- 3.2.1. instantiate ε := ε in line 3.1, from A2
      have s3_2_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε) := by exact (s3_1 ε hA2)
      -- 3.2.2. obtain δ from line 3.2.1
      obtain ⟨δ, ⟨⟨s3_2_2a, s3_2_2b⟩, s3_2_2c⟩⟩ := s3_2_1
      -- 3.2.3. mun:difference-shrinks, from 3.2.2
      have s3_2_3 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_shrinks (X := D) (Y := (Set.Ioo (c - δ) (c + δ) : Set ℝ)) (Z := ({c} : Set ℝ)) s3_2_2b)
      -- 3.2.4. substitute the domain of f = D (line 2) into line 3.2.3
      have s3_2_4 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ t \ ({c} : Set ℝ))) s2 s3_2_3
      -- 3.2.5. substitute the domain of q = D ∖ {c} (line 1) into line 3.2.4
      have s3_2_5 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ t)) s1.symm s3_2_4
      -- 3.2.6. restate 3.2.2
      have s3_2_6 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε := by exact s3_2_2c
      -- 3.2.7. proof
      have s3_2_7 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε := by
        intro x
        intro hA3
        -- 3.2.7.1. instantiate x := x in line 3.2.6, from A3
        have s3_2_7_1 : abs ((f x - f c) / (x - c) - L) < ε := by exact (s3_2_6 x hA3)
        -- 3.2.7.2. mun:abs-positive x := x − c, from A3
        have s3_2_7_2 : x - c ≠ 0 := by
          have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA3.1))
          exact hI
        -- 3.2.7.3. mun:punctured-interval-member a := c, from A3
        have s3_2_7_3 : x ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := c) (δ := δ) hA3)
        -- 3.2.7.4. mun:in-subset, from 3.2.4, 3.2.7.3
        have s3_2_7_4 : x ∈ D \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ)) (Y := D \ ({c} : Set ℝ)) (u := x) s3_2_4 s3_2_7_3)
        -- 3.2.7.5. instantiate x := x in H7, from 3.2.7.4
        have r210_1 : x - c ≠ 0 := by exact s3_2_7_2
        have s3_2_7_5 : q x = (f x - f c) / (x - c) := by exact (hH7 x s3_2_7_4)
        -- 3.2.7.6. substitute
        have r214_1 : x - c ≠ 0 := by exact s3_2_7_2
        have c1 : (f x - f c) / (x - c) = q x := congrArg (fun t : ℝ => t) s3_2_7_5.symm
        have row1 : abs (q x - L) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - L) < ε)) c1 s3_2_7_1
        exact row1
      -- 3.2.8. exhibit, from 3.2.2, 3.2.5, 3.2.7
      exact ⟨δ, ⟨⟨s3_2_2a, s3_2_5⟩, s3_2_7⟩⟩
    -- 3.3. def:limit f := q, a := c, from 3.2
    exact s3_2
  · skip
    intro hA4
    -- 3.4. def:limit f := q, a := c, from A4
    have s3_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε)) := hA4
    -- 3.5. proof
    have s3_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by
      intro ε
      intro hA5
      -- 3.5.1. instantiate ε := ε in line 3.4, from A5
      have s3_5_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε) := by exact (s3_4 ε hA5)
      -- 3.5.2. obtain δ from line 3.5.1
      obtain ⟨δ, ⟨⟨s3_5_2a, s3_5_2b⟩, s3_5_2c⟩⟩ := s3_5_1
      -- 3.5.3. substitute the domain of q = D ∖ {c} (line 1) into line 3.5.2
      have s3_5_3 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ t)) s1 s3_5_2b
      -- 3.5.4. mun:difference-subset
      have s3_5_4 : D \ ({c} : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := D) (Y := ({c} : Set ℝ)))
      -- 3.5.5. mun:subset-transitive, from 3.5.3, 3.5.4
      have s3_5_5 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ)) (Y := D \ ({c} : Set ℝ)) (Z := D) s3_5_3 s3_5_4)
      -- 3.5.6. mun:singleton-subset, from H4
      have s3_5_6 : ({c} : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := D) (a := c) hH4)
      -- 3.5.7. mun:union-subset, from 3.5.5, 3.5.6
      have s3_5_7 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ∪ ({c} : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ)) (Y := ({c} : Set ℝ)) (Z := D) s3_5_5 s3_5_6)
      -- 3.5.8. inequalities
      have s3_5_8 : c - δ < c := by linarith only [s3_5_2a]
      -- 3.5.9. inequalities
      have s3_5_9 : c < c + δ := by linarith only [s3_5_2a]
      -- 3.5.10. def:open-interval a := c − δ, b := c + δ, x := c, from 3.5.8, 3.5.9
      have s3_5_10 : c ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := c) (a := c - δ) (b := c + δ))).mpr ⟨⟨by trivial, s3_5_8⟩, s3_5_9⟩
      -- 3.5.11. mun:remove-and-restore, from 3.5.10
      have s3_5_11 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ∪ ({c} : Set ℝ) = (Set.Ioo (c - δ) (c + δ) : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_remove_and_restore (Y := (Set.Ioo (c - δ) (c + δ) : Set ℝ)) (a := c) s3_5_10)
      -- 3.5.12. substitute
      have s3_5_12 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D := by
        have c1 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ∪ ({c} : Set ℝ) = (Set.Ioo (c - δ) (c + δ) : Set ℝ) := congrArg (fun t : Set ℝ => t) s3_5_11
        have row1 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => t ⊆ D)) c1 s3_5_7
        have c2 : D = D := congrArg (fun t : Set ℝ => t) s2.symm
        have row2 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ t)) c2 row1
        exact row2
      -- 3.5.13. restate 3.5.2
      have s3_5_13 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε := by exact s3_5_2c
      -- 3.5.14. proof
      have s3_5_14 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε := by
        intro x
        intro hA6
        -- 3.5.14.1. instantiate x := x in line 3.5.13, from A6
        have s3_5_14_1 : abs (q x - L) < ε := by exact (s3_5_13 x hA6)
        -- 3.5.14.2. mun:abs-positive x := x − c, from A6
        have s3_5_14_2 : x - c ≠ 0 := by
          have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA6.1))
          exact hI
        -- 3.5.14.3. mun:punctured-interval-member a := c, from A6
        have s3_5_14_3 : x ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := c) (δ := δ) hA6)
        -- 3.5.14.4. mun:in-subset, from 3.5.3, 3.5.14.3
        have s3_5_14_4 : x ∈ D \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ)) (Y := D \ ({c} : Set ℝ)) (u := x) s3_5_3 s3_5_14_3)
        -- 3.5.14.5. instantiate x := x in H7, from 3.5.14.4
        have r302_1 : x - c ≠ 0 := by exact s3_5_14_2
        have s3_5_14_5 : q x = (f x - f c) / (x - c) := by exact (hH7 x s3_5_14_4)
        -- 3.5.14.6. substitute
        have r306_1 : x - c ≠ 0 := by exact s3_5_14_2
        have c1 : q x = (f x - f c) / (x - c) := congrArg (fun t : ℝ => t) s3_5_14_5
        have row1 : abs ((f x - f c) / (x - c) - L) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - L) < ε)) c1 s3_5_14_1
        exact row1
      -- 3.5.15. exhibit, from 3.5.2, 3.5.12, 3.5.14
      exact ⟨δ, ⟨⟨s3_5_2a, s3_5_12⟩, s3_5_14⟩⟩
    -- 3.6. D1, from 3.5
    exact s3_5

end Parley.Stdlib.Derivatives.DerivativeAsLimit
