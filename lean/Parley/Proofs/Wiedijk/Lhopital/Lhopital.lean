module

public import Reasoning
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
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Lhopital.QuotientBetween
public import Parley.Stdlib.Derivatives.DerivativeRealOn
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from proofs/wiedijk/lhopital.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Lhopital.Lhopital

theorem lhopital (a : ℝ) (b : ℝ) (c : ℝ) (hH3 : c ∈ (Set.Ioo a b : Set ℝ)) (L : ℝ) (f : ℝ → ℝ) (hH5 : Set.MapsTo f ((Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH6 : Set.MapsTo g ((Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (hH7 : ∀ d ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε))) (hH8 : ∀ d ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - 0) < ε))) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (g x - 0) < ε))) (hH11 : ∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) x ≠ 0) (q : ℝ → ℝ) (hD1 : ∀ x : ℝ, x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) → q x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) x / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) x) (r : ℝ → ℝ) (hD2 : ∀ x : ℝ, x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) → r x = f x / g x) (hH12 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (r x - L) < ε))) := by
  -- 1. mun:open-interval-real
  have s1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
  -- 2. mun:subset-transitive X := (a, b) ∖ {c}, Y := (a, b), Z := ℝ, from 1
  have r589_1 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Ioo a b : Set ℝ)) (Y := ({c} : Set ℝ)))
  have s2 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := (Set.univ : Set ℝ)) r589_1 s1)
  -- 3. mun:subset-self
  have s3 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)))
  -- 4. membership, from D1
  have r596_3 : ∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) x ≠ 0 := by exact hH11
  have s4 : ∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), True := by intro x h_x; exact by trivial
  -- 5. mun:function-into, from 4
  have s5 : Set.MapsTo q ((Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := q) (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 6. lem:quotient-between f := f, from H3, H7, H8, H9, H10, H11
  have s6 : ∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), g x ≠ 0 := by intro x h_x; (exact (Parley.Proofs.Wiedijk.Lhopital.QuotientBetween.quotient_between (a := a) (b := b) (c := c) hH3 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) hH7 hH8 hH9 hH10 hH11 (x := x) h_x).1)
  -- 7. membership, from D2
  have r609_3 : ∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), g x ≠ 0 := by exact s6
  have s7 : ∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), True := by intro x h_x; exact by trivial
  -- 8. mun:function-into, from 7
  have s8 : Set.MapsTo r ((Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := r) (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 9. def:limit a := c, f := q, from H12
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε)) := hH12
  -- 10. proof
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (r x - L) < ε)) := by
    intro ε
    intro hA1
    -- 10.1. instantiate ε := ε in line 9, from A1
    have s10_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (q x - L) < ε) := by exact (s9 ε hA1)
    -- 10.2. obtain δ from line 10.1
    obtain ⟨δ, ⟨⟨s10_2a, s10_2b⟩, s10_2c⟩⟩ := s10_1
    -- 10.3. substitute
    have s10_3 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by
      have c1 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) = (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (f := q) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact s10_2b
      exact row1
    -- 10.4. substitute
    have s10_4 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by
      have c1 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) = (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (f := r) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact s10_3
      exact row1
    -- 10.5. proof
    have s10_5 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (r x - L) < ε := by
      intro x
      intro hA2
      -- 10.5.1. mun:punctured-interval-member a := c, from A2
      have s10_5_1 : x ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := c) (δ := δ) hA2)
      -- 10.5.2. mun:in-subset, from 10.3, 10.5.1
      have s10_5_2 : x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (u := x) s10_3 s10_5_1)
      -- 10.5.3. obtain ξ: lem:quotient-between, from H3, H7, H8, H9, H10, H11, 10.5.2
      have r654_1 : g x ≠ 0 := by exact (s6 x s10_5_2)
      obtain ⟨ξ, s10_5_3a, s10_5_3b⟩ := (Parley.Proofs.Wiedijk.Lhopital.QuotientBetween.quotient_between (a := a) (b := b) (c := c) hH3 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) hH7 hH8 hH9 hH10 hH11 (x := x) s10_5_2).2
      -- 10.5.4. transitivity, from 10.5.3, A2
      have s10_5_4 : abs (ξ - c) < δ := by exact lt_trans s10_5_3b.1 hA2.2
      -- 10.5.5. mun:remove-member, from 10.5.3
      have s10_5_5 : ξ ∈ (Set.Ioo a b : Set ℝ) ∧ ξ ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := ξ))).mp s10_5_3a).1, by
        have hI : ξ ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := ξ))).mp s10_5_3a).2)
        exact hI⟩
      -- 10.5.6. mun:in-subset, from 1, 10.5.5
      -- 10.5.7. algebra, from 10.5.5
      have s10_5_7 : ξ - c ≠ 0 := by intro h; exact s10_5_5.2 (by linear_combination h)
      -- 10.5.8. mun:abs-positive x := ξ − c, from 10.5.7
      have s10_5_8 : 0 < abs (ξ - c) := by
        have hI : abs (ξ - c) > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (ξ : ℂ) - (c : ℂ)))).mp (by exact_mod_cast s10_5_7))
        exact hI
      -- 10.5.9. instantiate x := ξ in line 10.2, from 10.5.4, 10.5.6, 10.5.8
      have s10_5_9 : abs (q ξ - L) < ε := by exact (s10_2c ξ ⟨s10_5_8, s10_5_4⟩)
      -- 10.5.10. D1, from 10.5.3
      have r676_1 : (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ ≠ 0 := by exact (hH11 ξ s10_5_3a)
      have s10_5_10 : q ξ = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ := by simp (disch := omega) only [hD1 _ s10_5_3a]
      -- 10.5.11. D2, from 10.5.2
      have r680_1 : g x ≠ 0 := by exact (s6 x s10_5_2)
      have s10_5_11 : r x = f x / g x := by simp (disch := omega) only [hD2 _ s10_5_2]
      -- 10.5.12. calculation
      have r684_1 : x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact s10_5_2
      have s10_5_12 : r x = q ξ := by
        calc r x = f x / g x := s10_5_11
          _ = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ := s10_5_3b.2
          _ = q ξ := s10_5_10.symm
      -- 10.5.13. substitute r(x) = q(ξ) (line 10.5.12) into line 10.5.9
      have r691_1 : x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact s10_5_2
      exact Eq.subst (motive := (fun t : ℝ => abs (t - L) < ε)) s10_5_12.symm s10_5_9
    -- 10.6. exhibit, from 10.2, 10.4, 10.5
    exact ⟨δ, ⟨⟨s10_2a, s10_4⟩, s10_5⟩⟩
  -- 11. def:limit a := c, f := r, from 10
  exact s10

end Parley.Proofs.Wiedijk.Lhopital.Lhopital
