module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/cubic.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Cubic.Cubic

theorem cubic (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (x : ℂ) (hH6 : a ≠ 0) (M : ℂ) (hH8 : M = b ^ 2 - 3 * a * c) (N : ℂ) (hH10 : N = 2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) (G : ℂ) (hH12 : G ^ 2 = N ^ 2 - 4 * M ^ 3) (T : ℂ) (hH14 : T ^ 3 = (N + G) / 2) (hH15 : T ≠ 0) :
    (a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ (∃ r ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ), x = -((b + r * T + M / (r * T)) / (3 * a)))) := by
  -- 1. mun:i-complex
  -- 2. def:i
  have s2 : Complex.I * Complex.I = -1 := by exact Parley.Items.Stdlib.Numbers.def_i
  -- 3. real arithmetic
  have s3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := by
    have hr3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    linear_combination hr3
  -- 4. algebra, from 1, 2, 3
  have s4 : (Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) ^ 2 = -3 := by
    have s3_w : (Real.sqrt (3 : ℝ) : ℂ) ^ 2 = 3 := by have hyp := congrArg (fun x : ℝ => (x : ℂ)) s3; push_cast at hyp ⊢; linear_combination hyp
    linear_combination ((Real.sqrt (3 : ℝ) : ℂ) ^ 2) * s2 + (-1) * s3_w
  set! ω₁ : ℂ := (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 with hD1
  set! ω₂ : ℂ := (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 with hD2
  -- 5. algebra, from D1, D2, 1, 4
  have s5 : ω₁ * ω₂ = 1 := by
    simp only [hD1, hD2] at ⊢
    push_cast at ⊢
    linear_combination ((-1) / ((4))) * s4
  -- 6. contradiction
  have s6 : ω₁ ≠ 0 := by
    intro hS1
    -- 6.1. algebra, from S1, 5
    have s6_1 : (1 : ℂ) = 0 := by linear_combination (ω₂) * hS1 + (-1) * s5
    exact absurd s6_1 (by norm_num)
  -- 7. contradiction
  have s7 : ω₂ ≠ 0 := by
    intro hS2
    -- 7.1. algebra, from S2, 5
    have s7_1 : (1 : ℂ) = 0 := by linear_combination (ω₁) * hS2 + (-1) * s5
    exact absurd s7_1 (by norm_num)
  -- 8. algebra, from H12, H14, H15
  have s8 : T ^ 3 + M ^ 3 / T ^ 3 = N := by have hz1 : T ≠ 0 := hH15; linear_combination (norm := (field)) (((1 / 4 : ℂ)) / ((T ^ 3))) * hH12 + ((2 * T ^ 3 + G - N) / ((T ^ 3) * ((2 : ℂ)))) * hH14
  set! y : ℂ := 3 * a * x + b with hD3
  set! u : ℂ := y + T + M / T with hD4
  set! v : ℂ := y + ω₁ * T + M / (ω₁ * T) with hD5
  set! w : ℂ := y + ω₂ * T + M / (ω₂ * T) with hD6
  -- 9. algebra, from D3, H6, H8, H10
  have s9 : a * x ^ 3 + b * x ^ 2 + c * x + d = (y ^ 3 - 3 * M * y + N) / (27 * a ^ 2) := by
    simp only [hD3] at ⊢
    have hz1 : a ≠ 0 := hH6; linear_combination (norm := (field)) ((9 * a * x + 3 * b) / ((27 * a ^ 2))) * hH8 + ((-1) / ((27 * a ^ 2))) * hH10
  -- 10. algebra, from D1, D2, D5, D6, H15, 1, 4, 6, 7
  have s10 : v * w = y ^ 2 - (T + M / T) * y + T ^ 2 - M + M ^ 2 / T ^ 2 := by
    simp only [hD1] at s6
    simp only [hD2] at s7
    simp only [hD1, hD2, hD5, hD6] at ⊢
    push_cast at s6 s7 ⊢
    have hz1 : -1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul s6; have hz2 : T ≠ 0 := hH15; have hz3 : -1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul s7; linear_combination (norm := (field)) (((Real.sqrt (3 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 * T ^ 4 - T ^ 4 - 4 * M * T * y + 4 * M * T ^ 2 + 4 * M ^ 2) / ((-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) * (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) * (4) * (T) * (T))) * s4
  -- 11. calculation
  have r93_1 : T ≠ 0 := by exact hH15
  have s11 : y ^ 3 - 3 * M * y + N = u * (v * w) := by
    calc y ^ 3 - 3 * M * y + N = u * (y ^ 2 - (T + M / T) * y + T ^ 2 - M + M ^ 2 / T ^ 2) := by
          simp only [hD4] at ⊢
          have hz1 : T ≠ 0 := r93_1; linear_combination (norm := (field)) (-1) * s8
      _ = u * (v * w) := congrArg (fun t : ℂ => u * t) s10.symm
  -- 12. proof
  have s12 : ∀ r ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ), r * T ≠ 0 := by
    intro r hK
    -- 12.1. def:triple x := r, from K
    have s12_1 : (r = 1 ∨ r = (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) ∨ r = (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 := by exact ((Parley.Items.Stdlib.Sets.def_triple (u := (1 : ℂ)) (v := (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (w := (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (x := r))).mp hK
    -- 12.2. cases, from 12.1
    rcases s12_1 with (hC1 | hC2) | hC3
    · skip
      -- 12.2.1. arithmetic
      have s12_2_1 : (1 : ℤ) ≠ 0 := by norm_num
      -- 12.2.2. substitute
      have s12_2_2 : r ≠ 0 := by
        have c1 : 1 = r := congrArg (fun t : ℂ => t) hC1.symm
        have row1 : r ≠ 0 := by
          have s12_2_1_w : (1 : ℂ) ≠ 0 := by exact_mod_cast s12_2_1
          exact Eq.subst (motive := (fun t : ℂ => t ≠ 0)) c1 s12_2_1_w
        exact row1
      -- 12.2.3. membership, from C1
      -- 12.2.4. mun:product-nonzero x := r, y := T, from H15, 12.2.2, 12.2.3
      exact (Parley.Items.Stdlib.Numbers.mun_product_nonzero (x := r) (y := T) s12_2_2 hH15)
    · skip
      -- 12.2.5. substitute
      have s12_2_5 : r ≠ 0 := by
        have c1 : ω₁ = (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 := congrArg (fun t : ℂ => t) hD1
        have row1 : (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 ≠ 0 := Eq.subst (motive := (fun t : ℂ => t ≠ 0)) c1 s6
        have c2 : (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 = r := congrArg (fun t : ℂ => t) hC2.symm
        have row2 : r ≠ 0 := Eq.subst (motive := (fun t : ℂ => t ≠ 0)) c2 row1
        exact row2
      -- 12.2.6. membership, from C2, 1
      -- 12.2.7. mun:product-nonzero x := r, y := T, from H15, 12.2.5, 12.2.6
      exact (Parley.Items.Stdlib.Numbers.mun_product_nonzero (x := r) (y := T) s12_2_5 hH15)
    · skip
      -- 12.2.8. substitute
      have s12_2_8 : r ≠ 0 := by
        have c1 : ω₂ = (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 := congrArg (fun t : ℂ => t) hD2
        have row1 : (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 ≠ 0 := Eq.subst (motive := (fun t : ℂ => t ≠ 0)) c1 s7
        have c2 : (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 = r := congrArg (fun t : ℂ => t) hC3.symm
        have row2 : r ≠ 0 := Eq.subst (motive := (fun t : ℂ => t ≠ 0)) c2 row1
        exact row2
      -- 12.2.9. membership, from C3, 1
      -- 12.2.10. mun:product-nonzero x := r, y := T, from H15, 12.2.8, 12.2.9
      exact (Parley.Items.Stdlib.Numbers.mun_product_nonzero (x := r) (y := T) s12_2_8 hH15)
  -- 13. both directions
  have r156_1 : a ≠ 0 := by exact hH6
  have r156_2 : ∀ r ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ), r * T ≠ 0 := by exact s12
  constructor
  · skip
    intro hA1
    -- 13.1. calculation
    have s13_1 : u * (v * w) = 0 := by
      calc u * (v * w) = y ^ 3 - 3 * M * y + N := s11.symm
        _ = 0 := by have hz1 : a ≠ 0 := hH6; linear_combination (norm := (field)) (27 * a ^ 2) * hA1 + (-(27 * a ^ 2)) * s9
    -- 13.2. mun:zero-product x := u, y := v·w, from 13.1
    have s13_2 : u = 0 ∨ v * w = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := u) (y := v * w))).mp s13_1
    -- 13.3. cases, from 13.2
    rcases s13_2 with hC4 | hC5
    · skip
      -- 13.3.1. algebra, from C4, D3, D4, H6, H15
      have s13_3_1 : x = -((b + T + M / T) / (3 * a)) := by
        simp only [hD3, hD4] at hC4
        have hz1 : T ≠ 0 := hH15; have hz2 : a ≠ 0 := hH6; linear_combination (norm := (field)) ((1) / ((3 * a))) * hC4
      -- 13.3.2. mun:triple-members
      have s13_3_2 : (1 : ℂ) ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ) := by exact (Parley.Items.Stdlib.Sets.mun_triple_members_1 (u := (1 : ℂ)) (v := (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (w := (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2))
      -- 13.3.3. exhibit, from 13.3.1, 13.3.2
      have r184_1 : a ≠ 0 := by exact hH6
      have r184_2 : ∀ r ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ), r * T ≠ 0 := by exact s12
      exact ⟨(1 : ℂ), s13_3_2, by simpa only [one_mul] using s13_3_1⟩
    · skip
      -- 13.3.4. mun:zero-product x := v, y := w, from C5
      have s13_3_4 : v = 0 ∨ w = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := v) (y := w))).mp hC5
      -- 13.3.5. cases, from 13.3.4
      rcases s13_3_4 with hC6 | hC7
      · skip
        -- 13.3.5.1. algebra, from C6, D1, D3, D5, H6, H15, 1, 6
        have s13_3_5_1 : x = -((b + (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T + M / ((-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T)) / (3 * a)) := by
          simp only [hD1] at s6
          simp only [hD1, hD3, hD5] at hC6
          push_cast at s6 hC6
          have hz1 : -1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul s6; have hz2 : T ≠ 0 := hH15; have hz3 : a ≠ 0 := hH6; linear_combination (norm := (field)) ((4) / ((3 * a) * ((2 : ℂ)) * ((2 : ℂ)))) * hC6
        -- 13.3.5.2. mun:triple-members
        have s13_3_5_2 : (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ) := by exact (Parley.Items.Stdlib.Sets.mun_triple_members_2 (u := (1 : ℂ)) (v := (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (w := (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2))
        -- 13.3.5.3. exhibit, from 13.3.5.1, 13.3.5.2
        have r207_1 : a ≠ 0 := by exact hH6
        have r207_2 : ∀ r ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ), r * T ≠ 0 := by exact s12
        exact ⟨(-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, s13_3_5_2, s13_3_5_1⟩
      · skip
        -- 13.3.5.4. algebra, from C7, D2, D3, D6, H6, H15, 1, 7
        have s13_3_5_4 : x = -((b + (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T + M / ((-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T)) / (3 * a)) := by
          simp only [hD2] at s7
          simp only [hD2, hD3, hD6] at hC7
          push_cast at s7 hC7
          have hz1 : -1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul s7; have hz2 : T ≠ 0 := hH15; have hz3 : a ≠ 0 := hH6; linear_combination (norm := (field)) ((4) / ((3 * a) * ((2 : ℂ)) * ((2 : ℂ)))) * hC7
        -- 13.3.5.5. mun:triple-members
        have s13_3_5_5 : (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ) := by exact (Parley.Items.Stdlib.Sets.mun_triple_members_3 (u := (1 : ℂ)) (v := (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (w := (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2))
        -- 13.3.5.6. exhibit, from 13.3.5.4, 13.3.5.5
        have r221_1 : a ≠ 0 := by exact hH6
        have r221_2 : ∀ r ∈ ({(1 : ℂ), (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2} : Set ℂ), r * T ≠ 0 := by exact s12
        exact ⟨(-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2, s13_3_5_5, s13_3_5_4⟩
  · skip
    intro hA2
    -- 13.4. obtain r from A2
    obtain ⟨r, s13_4a, s13_4b⟩ := hA2
    -- 13.5. def:triple x := r, from 13.4
    have s13_5 : (r = 1 ∨ r = (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) ∨ r = (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 := by exact ((Parley.Items.Stdlib.Sets.def_triple (u := (1 : ℂ)) (v := (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (w := (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2) (x := r))).mp s13_4a
    -- 13.6. cases, from 13.5
    have s13_6 : u * (v * w) = 0 := by
      rcases s13_5 with (hC8 | hC9) | hC10
      · skip
        -- 13.6.1. substitute r = 1 (C8) into line 13.4
        have r241_1 : T ≠ 0 := by exact hH15
        have r241_2 : a ≠ 0 := by exact hH6
        have s13_6_1 : x = -((b + 1 * T + M / (1 * T)) / (3 * a)) := Eq.subst (motive := (fun t : ℂ => x = -((b + t * T + M / (t * T)) / (3 * a)))) hC8 s13_4b
        -- 13.6.2. algebra, from D3, D4, H6, H15, 13.6.1
        have s13_6_2 : u = 0 := by
          simp only [hD3, hD4] at ⊢
          have hz1 : T ≠ 0 := hH15; have hz2 : a ≠ 0 := hH6; linear_combination (norm := (field)) (3 * a) * s13_6_1
        -- 13.6.3. algebra, from 13.6.2
        linear_combination (v * w) * s13_6_2
      · skip
        -- 13.6.4. substitute r = (−1 + i·√3)/2 (C9) into line 13.4
        have r255_1 : a ≠ 0 := by exact hH6
        have r255_2 : T ≠ 0 := by exact hH15
        have r255_3 : (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 ≠ 0 := by exact s6
        have s13_6_4 : x = -((b + (-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T + M / ((-1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T)) / (3 * a)) := Eq.subst (motive := (fun t : ℂ => x = -((b + t * T + M / (t * T)) / (3 * a)))) hC9 s13_4b
        -- 13.6.5. algebra, from D1, D3, D5, H6, H15, 1, 6, 13.6.4
        have s13_6_5 : v = 0 := by
          simp only [hD1] at s6
          simp only [hD1, hD3, hD5] at ⊢
          push_cast at s6 ⊢
          have hz1 : -1 + Complex.I * (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul s6; have hz2 : T ≠ 0 := hH15; have hz3 : a ≠ 0 := hH6; linear_combination (norm := (field)) ((12 * a) / (((2 : ℂ)) * ((2 : ℂ)))) * s13_6_4
        -- 13.6.6. algebra, from 13.6.5
        linear_combination (u * w) * s13_6_5
      · skip
        -- 13.6.7. substitute r = (−1 − i·√3)/2 (C10) into line 13.4
        have r270_1 : a ≠ 0 := by exact hH6
        have r270_2 : T ≠ 0 := by exact hH15
        have r270_3 : (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 ≠ 0 := by exact s7
        have s13_6_7 : x = -((b + (-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T + M / ((-1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ)) / 2 * T)) / (3 * a)) := Eq.subst (motive := (fun t : ℂ => x = -((b + t * T + M / (t * T)) / (3 * a)))) hC10 s13_4b
        -- 13.6.8. algebra, from D2, D3, D6, H6, H15, 1, 7, 13.6.7
        have s13_6_8 : w = 0 := by
          simp only [hD2] at s7
          simp only [hD2, hD3, hD6] at ⊢
          push_cast at s7 ⊢
          have hz1 : -1 - Complex.I * (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul s7; have hz2 : T ≠ 0 := hH15; have hz3 : a ≠ 0 := hH6; linear_combination (norm := (field)) ((12 * a) / (((2 : ℂ)) * ((2 : ℂ)))) * s13_6_7
        -- 13.6.9. algebra, from 13.6.8
        linear_combination (u * v) * s13_6_8
    -- 13.7. calculation
    have s13_7 : y ^ 3 - 3 * M * y + N = 0 := by
      calc y ^ 3 - 3 * M * y + N = u * (v * w) := s11
        _ = 0 := s13_6
    -- 13.8. calculation
    have r287_1 : a ≠ 0 := by exact hH6
    calc a * x ^ 3 + b * x ^ 2 + c * x + d = (y ^ 3 - 3 * M * y + N) / (27 * a ^ 2) := s9
      _ = 0 / (27 * a ^ 2) := congrArg (fun t : ℂ => t / (27 * a ^ 2)) s13_7
      _ = 0 := by have hz1 : a ≠ 0 := r287_1; field

end Parley.Proofs.Wiedijk.Cubic.Cubic
