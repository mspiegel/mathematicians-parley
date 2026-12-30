module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeAsLimit
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Limits.LimitUnique

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeUnique

theorem derivative_unique (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (M : ℝ) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - M) < ε))) :
    L = M := by
  -- 1. mun:derivative-point-in-domain, from H1, H6
  have s1 : c ∈ D := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH6)
  -- 2. mun:difference-subset
  have s2 : D \ ({c} : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := D) (Y := ({c} : Set ℝ)))
  -- 3. mun:subset-transitive, from H1, 2
  have s3 : D \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := D \ ({c} : Set ℝ)) (Y := D) (Z := (Set.univ : Set ℝ)) s2 hH1)
  have r354_1 : ∀ x ∈ D \ ({c} : Set ℝ), x ≠ c := by
    intro x h_x
    have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp h_x).2)
    exact hI
  set! q : ℝ → ℝ := fun x : ℝ => (f x - f c) / (x - c) with hD6
  -- 4. D6
  have r358_1 : ∀ x ∈ D \ ({c} : Set ℝ), x ≠ c := by
    intro x h_x
    have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp h_x).2)
    exact hI
  have s4 : ∀ x ∈ D \ ({c} : Set ℝ), q x = (f x - f c) / (x - c) := by simp (disch := omega) only [hD6, implies_true]
  -- 5. proof
  have s5 : ∀ x ∈ D \ ({c} : Set ℝ), True := by
    intro x hK1
    -- 5.1. mun:remove-member u := x, Y := D, a := c, from K1
    have s5_1 : x ∈ D ∧ x ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp hK1).1, by
      have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp hK1).2)
      exact hI⟩
    -- 5.2. mun:in-subset, from K1, 3
    -- 5.3. algebra, from 5.1, 5.2
    have s5_3 : x - c ≠ 0 := by intro hyp; exact s5_1.2 (by linear_combination hyp)
    -- 5.4. membership, from D6, H2, K1, 1, 5.1, 5.2, 5.3
    exact trivial
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo q (D \ ({c} : Set ℝ)) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := q) (X := D \ ({c} : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. thm:derivative-as-limit, from H1, H6, 1, 4, 6
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε)) := by exact ((Parley.Stdlib.Derivatives.DerivativeAsLimit.derivative_as_limit (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) s1 (L := L) (q := q) (Set.mapsTo_univ _ _) s4)).mp hH6
  -- 8. thm:derivative-as-limit L := M, from H1, H7, 1, 4, 6
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - M) < ε)) := by exact ((Parley.Stdlib.Derivatives.DerivativeAsLimit.derivative_as_limit (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) s1 (L := M) (q := q) (Set.mapsTo_univ _ _) s4)).mp hH7
  -- 9. thm:limit-unique D := D ∖ {c}, f := q, a := c, from 3, 6, 7, 8
  exact (Parley.Stdlib.Limits.LimitUnique.limit_unique (D := D \ ({c} : Set ℝ)) s3 (f := q) (Set.mapsTo_univ _ _) (a := c) (L := L) (M := M) s7 s8)

end Parley.Stdlib.Derivatives.DerivativeUnique
