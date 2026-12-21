module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ContinuousAtEpsilon
public import Parley.Stdlib.Derivatives.DifferentiableContinuous
public import Parley.Stdlib.Derivatives.IntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.ContinuousExtension

theorem continuous_extension (U : Set ℝ) (hH1 : U ⊆ (Set.univ : Set ℝ)) (hH2 : U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U)) (c : ℝ) (hH3 : c ∈ U) (L : ℝ) (f : ℝ → ℝ) (hH5 : Set.MapsTo f (U \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (F : ℝ → ℝ) (hH6 : Set.MapsTo F U (Set.univ : Set ℝ)) (hH7 : ∀ x ∈ U \ ({c} : Set ℝ), F x = f x) (hH8 : F c = L) (hH9 : ∀ a ∈ U \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs ((f x - f a) / (x - a) - L) < ε))) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < ε))) :
    (U ⊆ U ∧ (∀ c ∈ U, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - c) < δ → abs (F x - F c) < ε)))) := by
  -- 1. mun:subset-self
  have s1 : U ⊆ U := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := U))
  -- 2. substitute
  have s2 : U ⊆ U := by
    have c1 : U = U := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := U) (f := F) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : U ⊆ U := Eq.subst (motive := (fun t : Set ℝ => U ⊆ t)) c1 s1
    exact row1
  -- 3. proof
  have s3 : ∀ b ∈ U, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - b) < δ → abs (F x - F b) < ε)) := by
    intro b hK1
    -- 3.1. mun:in-subset, from H1, K1
    -- 3.2. axi:excluded-middle P := b = c
    have s3_2 : b = c ∨ b ≠ c := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := b = c))
    -- 3.3. cases, from 3.2
    rcases s3_2 with hC1 | hC4
    · skip
      -- 3.3.1. def:limit a := c, from H10
      have s3_3_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < ε)) := hH10
      -- 3.3.2. proof
      have s3_3_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - c) < δ → abs (F x - F c) < ε)) := by
        intro ε
        intro hK3
        -- 3.3.2.1. instantiate ε := ε in line 3.3.1, from K3
        have s3_3_2_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < ε) := by exact (s3_3_1 ε hK3)
        -- 3.3.2.2. obtain p from line 3.3.2.1
        obtain ⟨p, ⟨⟨s3_3_2_2a, s3_3_2_2b⟩, s3_3_2_2c⟩⟩ := s3_3_2_1
        -- 3.3.2.3. restate 3.3.2.2
        have s3_3_2_3 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs (f x - L) < ε := by exact s3_3_2_2c
        -- 3.3.2.4. proof
        have s3_3_2_4 : ∀ x ∈ U, abs (x - c) < p → abs (F x - F c) < ε := by
          intro x hK4
          intro hK5
          -- 3.3.2.4.1. mun:in-subset, from H1, K4
          -- 3.3.2.4.2. axi:excluded-middle P := x = c
          have s3_3_2_4_2 : x = c ∨ x ≠ c := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = c))
          -- 3.3.2.4.3. cases, from 3.3.2.4.2
          rcases s3_3_2_4_2 with hC2 | hC3
          · skip
            -- 3.3.2.4.3.1. calculation
            have s3_3_2_4_3_1 : F x - F c = 0 := by
              calc F x - F c = F c - F c := congrArg (fun t : ℝ => F t - F c) hC2
                _ = 0 := by ring1
            -- 3.3.2.4.3.2. calculation
            have s3_3_2_4_3_2 : abs (F x - F c) = 0 := by
              calc abs (F x - F c) = abs 0 := congrArg (fun t : ℝ => abs t) s3_3_2_4_3_1
                _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
            -- 3.3.2.4.3.3. transitivity, from 3.3.2.4.3.2, K3
            exact Eq.trans_lt s3_3_2_4_3_2 hK3
          · skip
            -- 3.3.2.4.3.4. algebra, from C3, 3.3.2.4.1
            have s3_3_2_4_3_4 : x - c ≠ 0 := by intro h; exact hC3 (by linear_combination h)
            -- 3.3.2.4.3.5. mun:abs-positive x := x − c, from 3.3.2.4.1, 3.3.2.4.3.4
            have s3_3_2_4_3_5 : 0 < abs (x - c) := by
              have hI : abs (x - c) > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mp (by exact_mod_cast s3_3_2_4_3_4))
              exact hI
            -- 3.3.2.4.3.6. instantiate x := x in line 3.3.2.3, from K5, 3.3.2.4.1, 3.3.2.4.3.5
            have s3_3_2_4_3_6 : abs (f x - L) < ε := by exact (s3_3_2_3 x ⟨s3_3_2_4_3_5, hK5⟩)
            -- 3.3.2.4.3.7. mun:remove-member u := x, Y := U, a := c, from C3, K4
            have s3_3_2_4_3_7 : x ∈ U \ ({c} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := U) (a := c) (u := x))).mpr ⟨hK4, hC3⟩
            -- 3.3.2.4.3.8. instantiate x := x in H7, from 3.3.2.4.3.7
            have s3_3_2_4_3_8 : F x = f x := by exact (hH7 x s3_3_2_4_3_7)
            -- 3.3.2.4.3.9. substitute f(x) = F(x) (line 3.3.2.4.3.8) into line 3.3.2.4.3.6
            have s3_3_2_4_3_9 : abs (F x - L) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - L) < ε)) s3_3_2_4_3_8.symm s3_3_2_4_3_6
            -- 3.3.2.4.3.10. substitute L = F(c) (H8) into line 3.3.2.4.3.9
            exact Eq.subst (motive := (fun t : ℝ => abs (F x - t) < ε)) hH8.symm s3_3_2_4_3_9
        -- 3.3.2.5. exhibit, from 3.3.2.2, 3.3.2.4
        exact ⟨p, ⟨s3_3_2_2a, s3_3_2_4⟩⟩
      -- 3.3.3. substitute
      have c1 : c = b := congrArg (fun t : ℝ => t) hC1.symm
      have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - b) < δ → abs (F x - F b) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - t) < δ → abs (F x - F t) < ε)))) c1 s3_3_2
      exact row1
    · skip
      -- 3.3.4. mun:remove-member u := b, Y := U, a := c, from C4, K1
      have s3_3_4 : b ∈ U \ ({c} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := U) (a := c) (u := b))).mpr ⟨hK1, hC4⟩
      -- 3.3.5. D3, from H9
      have s3_3_5 : ∀ y ∈ U \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (y - δ) (y + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - y) ∧ abs (x - y) < δ → abs ((f x - f y) / (x - y) - L) < ε)) := hH9
      -- 3.3.6. instantiate y := b in line 3.3.5, from 3.3.4
      have s3_3_6 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (b - δ) (b + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - b) ∧ abs (x - b) < δ → abs ((f x - f b) / (x - b) - L) < ε)) := by exact (s3_3_5 b s3_3_4)
      -- 3.3.7. D2, from 3.3.6
      have s3_3_7 : ∃ M : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (b - δ) (b + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - b) ∧ abs (x - b) < δ → abs ((f x - f b) / (x - b) - M) < ε)) := s3_3_6
      -- 3.3.8. obtain M from line 3.3.7
      obtain ⟨M, s3_3_8⟩ := s3_3_7
      -- 3.3.9. mun:difference-subset
      have s3_3_9 : U \ ({c} : Set ℝ) ⊆ U := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := U) (Y := ({c} : Set ℝ)))
      -- 3.3.10. mun:subset-transitive, from H1, 3.3.9
      have s3_3_10 : U \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := U \ ({c} : Set ℝ)) (Y := U) (Z := (Set.univ : Set ℝ)) s3_3_9 hH1)
      -- 3.3.11. D1, from 3.3.8
      have s3_3_11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (b - δ) (b + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - b) ∧ abs (x - b) < δ → abs ((f x - f b) / (x - b) - M) < ε)) := s3_3_8
      -- 3.3.12. instantiate ε := 1 in line 3.3.11
      have r2400_1 : (1 : ℤ) > 0 := by norm_num
      have s3_3_12 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (b - δ) (b + δ) : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - b) ∧ abs (x - b) < δ → abs ((f x - f b) / (x - b) - M) < 1) := by exact (s3_3_11 (1 : ℝ) (by norm_num))
      -- 3.3.13. obtain s from line 3.3.12
      obtain ⟨s, ⟨⟨s3_3_13a, s3_3_13b⟩, s3_3_13c⟩⟩ := s3_3_12
      -- 3.3.14. substitute
      have s3_3_14 : (Set.Ioo (b - s) (b + s) : Set ℝ) ⊆ U \ ({c} : Set ℝ) := by
        have c1 : U \ ({c} : Set ℝ) = U \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := U \ ({c} : Set ℝ)) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
        have row1 : (Set.Ioo (b - s) (b + s) : Set ℝ) ⊆ U \ ({c} : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (b - s) (b + s) : Set ℝ) ⊆ t)) c1 s3_3_13b
        exact row1
      -- 3.3.15. thm:differentiable-continuous D := U ∖ {c}, c := b, L := M, from H5, 3.1, 3.3.8, 3.3.10
      have s3_3_15 : b ∈ U \ ({c} : Set ℝ) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (b - δ) (b + δ) : Set ℝ) \ ({b} : Set ℝ) ⊆ U \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - b) ∧ abs (x - b) < δ → abs (f x - f b) < ε))) := by exact (Parley.Stdlib.Derivatives.DifferentiableContinuous.differentiable_continuous (D := U \ ({c} : Set ℝ)) s3_3_10 (f := f) (Set.mapsTo_univ _ _) (c := b) (L := M) s3_3_8)
      -- 3.3.16. thm:continuous-at-epsilon D := U ∖ {c}, c := b, from H5, 3.1, 3.3.10, 3.3.15
      have s3_3_16 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U \ ({c} : Set ℝ), abs (x - b) < δ → abs (f x - f b) < ε)) := by exact (Parley.Stdlib.Continuity.ContinuousAtEpsilon.continuous_at_epsilon (D := U \ ({c} : Set ℝ)) s3_3_10 (f := f) (Set.mapsTo_univ _ _) (c := b) s3_3_15)
      -- 3.3.17. instantiate x := b in H7, from 3.3.4
      have s3_3_17 : F b = f b := by exact (hH7 b s3_3_4)
      -- 3.3.18. proof
      intro ε
      intro hK7
      -- 3.3.18.1. instantiate ε := ε in line 3.3.16, from K7
      have s3_3_18_1 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U \ ({c} : Set ℝ), abs (x - b) < δ → abs (f x - f b) < ε) := by exact (s3_3_16 ε hK7)
      -- 3.3.18.2. obtain p from line 3.3.18.1
      obtain ⟨p, ⟨s3_3_18_2a, s3_3_18_2b⟩⟩ := s3_3_18_1
      set m : ℝ := min p s with hD6
      -- 3.3.18.3. mun:lt-min z := 0, x := p, y := s, from D6, 3.3.13, 3.3.18.2
      have s3_3_18_3 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := s))).mpr ⟨s3_3_18_2a, s3_3_13a⟩
      -- 3.3.18.4. proof
      have s3_3_18_4 : ∀ x ∈ U, abs (x - b) < m → abs (F x - F b) < ε := by
        intro x hK8
        intro hK9
        -- 3.3.18.4.1. mun:in-subset, from H1, K8
        -- 3.3.18.4.2. mun:lt-min z := |x − b|, x := p, y := s, from D6, K9
        have s3_3_18_4_2a : abs (x - b) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - b)) (x := p) (y := s))).mp hK9).1
        have s3_3_18_4_2b : abs (x - b) < s := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - b)) (x := p) (y := s))).mp hK9).2
        -- 3.3.18.4.3. mun:interval-member a := b, δ := s, from 3.1, 3.3.18.4.1, 3.3.18.4.2
        have s3_3_18_4_3 : x ∈ (Set.Ioo (b - s) (b + s) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := b) (δ := s) s3_3_18_4_2b)
        -- 3.3.18.4.4. mun:in-subset, from 3.3.14, 3.3.18.4.3
        have s3_3_18_4_4 : x ∈ U \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (b - s) (b + s) : Set ℝ)) (Y := U \ ({c} : Set ℝ)) (u := x) s3_3_14 s3_3_18_4_3)
        -- 3.3.18.4.5. instantiate x := x in line 3.3.18.2, from 3.3.18.4.2, 3.3.18.4.4
        have s3_3_18_4_5 : abs (f x - f b) < ε := by exact (s3_3_18_2b x s3_3_18_4_4 s3_3_18_4_2a)
        -- 3.3.18.4.6. instantiate x := x in H7, from 3.3.18.4.4
        have s3_3_18_4_6 : F x = f x := by exact (hH7 x s3_3_18_4_4)
        -- 3.3.18.4.7. substitute f(x) = F(x) (line 3.3.18.4.6) into line 3.3.18.4.5
        have s3_3_18_4_7 : abs (F x - f b) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - f b) < ε)) s3_3_18_4_6.symm s3_3_18_4_5
        -- 3.3.18.4.8. substitute f(b) = F(b) (line 3.3.17) into line 3.3.18.4.7
        exact Eq.subst (motive := (fun t : ℝ => abs (F x - t) < ε)) s3_3_17.symm s3_3_18_4_7
      -- 3.3.18.5. exhibit, from 3.3.18.3, 3.3.18.4
      exact ⟨m, ⟨s3_3_18_3, s3_3_18_4⟩⟩
  -- 4. def:continuous-on f := F, D := U, from 2, 3
  exact ⟨s2, s3⟩

end Parley.Stdlib.Derivatives.ContinuousExtension
