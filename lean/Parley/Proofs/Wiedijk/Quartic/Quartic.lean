module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Tauto
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Wiedijk.Quartic.HalfRootNonzero

/-! Written from proofs/wiedijk/quartic.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Quartic.Quartic

theorem quartic (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) (x : ℂ) (P : ℂ) (hH7 : P = b - 3 / 8 * a ^ 2) (Q : ℂ) (hH9 : Q = c - a * b / 2 + a ^ 3 / 8) (R : ℂ) (hH11 : R = d - c * a / 4 + (a ^ 2 * b / 16 - 3 / 256 * a ^ 4)) (U : ℂ) (hH13 : U = P ^ 2 + 12 * R) (V : ℂ) (hH15 : V = -(2 * P ^ 3) - 27 * Q ^ 2 + 72 * (P * R)) (W : ℂ) (hH17 : W ^ 2 = V ^ 2 - 4 * U ^ 3) (T : ℂ) (hH19 : T ^ 3 = (V + W) / 2) (hH20 : T ≠ 0) (M : ℂ) (hH22 : M = -((2 * P + T + U / T) / 3)) (hH23 : M ≠ 0) (S : ℂ) (hH25 : 4 * S ^ 2 = M) (I : ℂ) (hH27 : I ^ 2 = -(S ^ 2) - P / 2 + Q / 4 / S) (J : ℂ) (hH29 : J ^ 2 = -(S ^ 2) - P / 2 - Q / 4 / S) :
    (x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d = 0 ↔ (x = -(a / 4) - S + I ∨ x = -(a / 4) - S - I) ∨ x = -(a / 4) + S + J ∨ x = -(a / 4) + S - J) := by
  have r51_1 : S ≠ 0 := by exact (Parley.Proofs.Wiedijk.Quartic.HalfRootNonzero.half_root_nonzero (M := M) hH23 (S := S) hH25)
  have r54_1 : S ≠ 0 := by exact (Parley.Proofs.Wiedijk.Quartic.HalfRootNonzero.half_root_nonzero (M := M) hH23 (S := S) hH25)
  -- 1. lem:half-root-nonzero, from H23, H25
  have s1 : S ≠ 0 := by exact (Parley.Proofs.Wiedijk.Quartic.HalfRootNonzero.half_root_nonzero (M := M) hH23 (S := S) hH25)
  -- 2. algebra, from H17, H19, H20
  have s2 : T ^ 3 + U ^ 3 / T ^ 3 = V := by have hz1 : T ≠ 0 := hH20; linear_combination (norm := (field)) (((1 / 4 : ℂ)) / ((T ^ 3))) * hH17 + ((2 * T ^ 3 - V + W) / ((T ^ 3) * ((2 : ℂ)))) * hH19
  -- 3. algebra, from H20, 2
  have s3 : (T + U / T) ^ 3 - 3 * U * (T + U / T) - V = 0 := by have hz1 : T ≠ 0 := hH20; linear_combination (norm := (field)) s2
  -- 4. algebra, from H20, H22
  have s4 : T + U / T = -(3 * M) - 2 * P := by have hz1 : T ≠ 0 := hH20; linear_combination (norm := (field)) ((9) / (((3 : ℂ)))) * hH22
  -- 5. calculation
  have r70_1 : T ≠ 0 := by exact hH20
  have s5 : 27 * (M * (P + M) ^ 2 - Q ^ 2 - 4 * R * M) = 0 := by
    calc 27 * (M * (P + M) ^ 2 - Q ^ 2 - 4 * R * M) = -((-(3 * M) - 2 * P) ^ 3) + 3 * U * (-(3 * M) - 2 * P) + V := by linear_combination (9 * M + 6 * P) * hH13 + (-1) * hH15
      _ = -((T + U / T) ^ 3) + 3 * U * (T + U / T) + V := congrArg (fun t : ℂ => -(t ^ 3) + 3 * U * t + V) s4.symm
      _ = 0 := by have hz1 : T ≠ 0 := r70_1; linear_combination (norm := (field)) (-1) * s3
  -- 6. algebra, from 5
  have s6 : M * (P + M) ^ 2 - Q ^ 2 - 4 * R * M = 0 := by linear_combination ((1 / 27 : ℂ)) * s5
  set! y : ℂ := x + a / 4 with hD1
  set! u : ℂ := (y + S - I) * (y + S + I) with hD2
  set! v : ℂ := (y - S - J) * (y - S + J) with hD3
  -- 7. algebra, from D2, H27, 1
  have s7 : u = y ^ 2 + 2 * S * y + 2 * S ^ 2 + P / 2 - Q / 4 / S := by
    simp only [hD2] at ⊢
    have hz1 : S ≠ 0 := s1; linear_combination (norm := (field)) ((-64) / ((8) * (8))) * hH27
  -- 8. algebra, from D3, H29, 1
  have s8 : v = y ^ 2 - 2 * S * y + 2 * S ^ 2 + P / 2 + Q / 4 / S := by
    simp only [hD3] at ⊢
    have hz1 : S ≠ 0 := s1; linear_combination (norm := (field)) ((-64) / ((8) * (8))) * hH29
  -- 9. calculation
  have r98_1 : S ≠ 0 := by exact s1
  have s9 : x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d = u * v := by
    calc x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d = y ^ 4 + (b - 3 / 8 * a ^ 2) * y ^ 2 + (c - a * b / 2 + a ^ 3 / 8) * y + (d - c * a / 4 + (a ^ 2 * b / 16 - 3 / 256 * a ^ 4)) := by
          simp only [hD1] at s7 s8 ⊢
          ring1
      _ = y ^ 4 + P * y ^ 2 + (c - a * b / 2 + a ^ 3 / 8) * y + (d - c * a / 4 + (a ^ 2 * b / 16 - 3 / 256 * a ^ 4)) := congrArg (fun t : ℂ => y ^ 4 + t * y ^ 2 + (c - a * b / 2 + a ^ 3 / 8) * y + (d - c * a / 4 + (a ^ 2 * b / 16 - 3 / 256 * a ^ 4))) hH7.symm
      _ = y ^ 4 + P * y ^ 2 + Q * y + (d - c * a / 4 + (a ^ 2 * b / 16 - 3 / 256 * a ^ 4)) := congrArg (fun t : ℂ => y ^ 4 + P * y ^ 2 + t * y + (d - c * a / 4 + (a ^ 2 * b / 16 - 3 / 256 * a ^ 4))) hH9.symm
      _ = y ^ 4 + P * y ^ 2 + Q * y + R := congrArg (fun t : ℂ => y ^ 4 + P * y ^ 2 + Q * y + t) hH11.symm
      _ = (y ^ 2 + 2 * S * y + 2 * S ^ 2 + P / 2 - Q / 4 / S) * (y ^ 2 - 2 * S * y + 2 * S ^ 2 + P / 2 + Q / 4 / S) := by have hz1 : S ≠ 0 := r98_1; linear_combination (norm := (field)) ((-(64 * S ^ 4) - 16 * M * S ^ 2 - 32 * P * S ^ 2 - 8 * M * P - 4 * M ^ 2 - 4 * P ^ 2 + 16 * R) / ((S) * (S) * (64))) * hH25 + ((-4) / ((S) * (S) * (64))) * s6
      _ = (y ^ 2 + 2 * S * y + 2 * S ^ 2 + P / 2 - Q / 4 / S) * v := congrArg (fun t : ℂ => (y ^ 2 + 2 * S * y + 2 * S ^ 2 + P / 2 - Q / 4 / S) * t) s8.symm
      _ = u * v := congrArg (fun t : ℂ => t * v) s7.symm
  -- 10. both directions
  constructor
  · skip
    intro hA1
    -- 10.1. calculation
    have s10_1 : u * v = 0 := by
      calc u * v = x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d := s9.symm
        _ = 0 := hA1
    -- 10.2. mun:zero-product x := u, y := v, from 10.1
    have s10_2 : u = 0 ∨ v = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := u) (y := v))).mp s10_1
    -- 10.3. cases, from 10.2
    rcases s10_2 with hC1 | hC4
    · skip
      -- 10.3.1. mun:zero-product x := y + S − I, y := y + S + I, from C1, D2
      have s10_3_1 : y + S - I = 0 ∨ y + S + I = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := y + S - I) (y := y + S + I))).mp hC1
      -- 10.3.2. cases, from 10.3.1
      have s10_3_2 : x = -(a / 4) - S + I ∨ x = -(a / 4) - S - I := by
        rcases s10_3_1 with hC2 | hC3
        · skip
          -- 10.3.2.1. algebra, from C2, D1
          have s10_3_2_1 : x = -(a / 4) - S + I := by
            simp only [hD1] at hC2
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC2
          -- 10.3.2.2. mun:or-left, from 10.3.2.1
          exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := x = -(a / 4) - S + I) (Q := x = -(a / 4) - S - I) s10_3_2_1)
        · skip
          -- 10.3.2.3. algebra, from C3, D1
          have s10_3_2_3 : x = -(a / 4) - S - I := by
            simp only [hD1] at hC3
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC3
          -- 10.3.2.4. mun:or-right, from 10.3.2.3
          exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := x = -(a / 4) - S + I) (Q := x = -(a / 4) - S - I) s10_3_2_3)
      -- 10.3.3. mun:or-left, from 10.3.2
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := x = -(a / 4) - S + I ∨ x = -(a / 4) - S - I) (Q := x = -(a / 4) + S + J ∨ x = -(a / 4) + S - J) s10_3_2)
    · skip
      -- 10.3.4. mun:zero-product x := y − S − J, y := y − S + J, from C4, D3
      have s10_3_4 : y - S - J = 0 ∨ y - S + J = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := y - S - J) (y := y - S + J))).mp hC4
      -- 10.3.5. cases, from 10.3.4
      have s10_3_5 : x = -(a / 4) + S + J ∨ x = -(a / 4) + S - J := by
        rcases s10_3_4 with hC5 | hC6
        · skip
          -- 10.3.5.1. algebra, from C5, D1
          have s10_3_5_1 : x = -(a / 4) + S + J := by
            simp only [hD1] at hC5
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC5
          -- 10.3.5.2. mun:or-left, from 10.3.5.1
          exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := x = -(a / 4) + S + J) (Q := x = -(a / 4) + S - J) s10_3_5_1)
        · skip
          -- 10.3.5.3. algebra, from C6, D1
          have s10_3_5_3 : x = -(a / 4) + S - J := by
            simp only [hD1] at hC6
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC6
          -- 10.3.5.4. mun:or-right, from 10.3.5.3
          exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := x = -(a / 4) + S + J) (Q := x = -(a / 4) + S - J) s10_3_5_3)
      -- 10.3.6. mun:or-right, from 10.3.5
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := x = -(a / 4) - S + I ∨ x = -(a / 4) - S - I) (Q := x = -(a / 4) + S + J ∨ x = -(a / 4) + S - J) s10_3_5)
  · skip
    intro hA2
    -- 10.4. cases, from A2
    have s10_4 : u * v = 0 := by
      rcases (show (x = -(a / 4) - S + I ∨ x = -(a / 4) - S - I) ∨ (x = -(a / 4) + S + J ∨ x = -(a / 4) + S - J) by have := hA2; tauto) with hC7 | hC10
      · skip
        -- 10.4.1. cases, from C7
        rcases hC7 with hC8 | hC9
        · skip
          -- 10.4.1.1. algebra, from C8, D1
          have s10_4_1_1 : y + S - I = 0 := by
            simp only [hD1] at ⊢
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC8
          -- 10.4.1.2. algebra, from D2, 10.4.1.1
          simp only [hD2] at ⊢
          linear_combination (I * v + S * v + v * y) * s10_4_1_1
        · skip
          -- 10.4.1.3. algebra, from C9, D1
          have s10_4_1_3 : y + S + I = 0 := by
            simp only [hD1] at ⊢
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC9
          -- 10.4.1.4. algebra, from D2, 10.4.1.3
          simp only [hD2] at ⊢
          linear_combination (-(I * v) + S * v + v * y) * s10_4_1_3
      · skip
        -- 10.4.2. cases, from C10
        rcases hC10 with hC11 | hC12
        · skip
          -- 10.4.2.1. algebra, from C11, D1
          have s10_4_2_1 : y - S - J = 0 := by
            simp only [hD1] at ⊢
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC11
          -- 10.4.2.2. algebra, from D3, 10.4.2.1
          simp only [hD3] at ⊢
          linear_combination (J * u - S * u + u * y) * s10_4_2_1
        · skip
          -- 10.4.2.3. algebra, from C12, D1
          have s10_4_2_3 : y - S + J = 0 := by
            simp only [hD1] at ⊢
            linear_combination ((16) / (((4 : ℂ)) * ((4 : ℂ)))) * hC12
          -- 10.4.2.4. algebra, from D3, 10.4.2.3
          simp only [hD3] at ⊢
          linear_combination (-(J * u) - S * u + u * y) * s10_4_2_3
    -- 10.5. calculation
    calc x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d = u * v := s9
      _ = 0 := s10_4

end Parley.Proofs.Wiedijk.Quartic.Quartic
