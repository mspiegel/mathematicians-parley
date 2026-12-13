module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Matrices
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Matrices.AdjugateOfACharacteristicMatrixComplex
public import Parley.Stdlib.Matrices.CoefficientsOfEqualMatrixPolynomialsComplex

/-! Written from proofs/wiedijk/cayley-hamilton.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CayleyHamilton.CayleyHamilton

theorem cayley_hamilton (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (p : ℂ → ℂ) (hD3 : ∀ t : ℂ, p t = Matrix.det (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A)) (c : ℤ → ℂ) (hH4 : ∀ t : ℂ, p t = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat : ℂ))) :
    (∑ k ∈ Finset.Icc (0 : ℤ) n, c k • A ^ k.toNat) = (0 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) := by
  set I : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) with hD1
  set O : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := (0 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) with hD2
  -- 1. obtain B: thm:adjugate-of-a-characteristic-matrix-complex, from D1
  obtain ⟨B, s1a, s1b⟩ := (Parley.Stdlib.Matrices.AdjugateOfACharacteristicMatrixComplex.adjugate_of_a_characteristic_matrix_complex (n := n) hH1 (A := A))
  set F : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => @ite _ (k ∈ Finset.Icc (0 : ℤ) (n - 1)) (Classical.propDecidable (k ∈ Finset.Icc (0 : ℤ) (n - 1))) (B k) O with hD4
  set C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => F (k - 1) - A * F k with hD5
  set E : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => c k • I with hD6
  set H : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => A ^ k.toNat * F (k - 1) with hD7
  -- 2. contradiction
  have s2 : ¬ (0 - 1 : ℤ) ∈ Finset.Icc (0 : ℤ) (n - 1) := by
    intro hS1
    -- 2.1. mun:range-bounds a := 0, b := n − 1, k := 0 − 1, from S1
    have s2_1 : (0 : ℤ) ≤ 0 - 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (0 : ℤ)) (b := n - 1) (k := (0 - 1 : ℤ)) hS1)
    -- 2.2. arithmetic
    have s2_2 : ¬ (0 : ℤ) ≤ 0 - 1 := by norm_num
    exact s2_2 s2_1
  -- 3. contradiction
  have s3 : ¬ n ∈ Finset.Icc (0 : ℤ) (n - 1) := by
    intro hS2
    -- 3.1. mun:range-bounds a := 0, b := n − 1, k := n, from S2
    have s3_1 : n ≤ n - 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n - 1) (k := n) hS2)
    -- 3.2. inequalities
    have s3_2 : ¬ n ≤ n - 1 := by linarith
    exact s3_2 s3_1
  -- 4. D4, from 2
  have s4 : F (0 - 1) = O := by simp (disch := omega) only [hD4, ↓ite_eq_right s2]
  -- 5. D4, from 3
  have s5 : F n = O := by simp (disch := omega) only [hD4, ↓ite_eq_right s3]
  -- 6. algebra
  have s6 : n + 1 - 1 = n := by ring1
  -- 7. proof
  -- what this block shows, Lean's types give
  -- 8. proof
  -- what this block shows, Lean's types give
  -- 9. proof
  -- what this block shows, Lean's types give
  -- 10. membership, from D7, 7
  -- 11. proof
  have s11 : ∀ t : ℂ, (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • C k) = (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • E k) := by
    intro t
    set G : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => t ^ k.toNat • F (k - 1) with hD8
    -- 11.1. membership, from D8, 7
    -- 11.2. thm:product-with-the-adjugate-complex A := t·I − A, from D1
    have s11_2 : (t • I - A) * Matrix.adjugate (t • I - A) = Matrix.det (t • I - A) • I := by
      simp only [hD1] at ⊢
      push_cast at ⊢
      (have h := (Parley.Items.Stdlib.Matrices.thm_product_with_the_adjugate_complex (n := n) hH1 (A := t • I - A)); push_cast at h; exact h)
    -- 11.3. instantiate t := t in line 1
    have s11_3 : Matrix.adjugate (t • I - A) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by exact (s1b t)
    -- 11.4. calculation
    have s11_4 : Matrix.det (t • I - A) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat : ℂ)) := by
      calc Matrix.det (t • I - A) = p t := by simp (disch := omega) only [hD3]
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat : ℂ)) := by exact (hH4 t)
    -- 11.5. proof
    have s11_5 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → t ^ k.toNat • C k = (t • I - A) * t ^ k.toNat • F k + (G k - G (k + 1)) := by
      intro k hK5
      have hK5_bounds := Finset.mem_Icc.mp hK5
      -- 11.5.1. mun:exponent-step a := t, m := k
      have s11_5_1 : t ^ (k + 1).toNat = t ^ k.toNat * t := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := t) (m := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK5).1))
      -- 11.5.2. algebra
      have s11_5_2 : k + 1 - 1 = k := by ring1
      -- 11.5.3. D8, from K5
      have s11_5_3 : G k = t ^ k.toNat • F (k - 1) := by simp (disch := omega) only [hD8]
      -- 11.5.4. calculation
      have s11_5_4 : G (k + 1) = t ^ (k + 1).toNat • F k := by
        calc G (k + 1) = t ^ (k + 1).toNat • F (k + 1 - 1) := by simp (disch := omega) only [hD8]
          _ = t ^ (k + 1).toNat • F k := congrArg (fun u : ℤ => t ^ (k + 1).toNat • F u) s11_5_2
      -- 11.5.5. calculation
      have r141_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact hK5
      calc t ^ k.toNat • C k = t ^ k.toNat • (F (k - 1) - A * F k) := by simp (disch := omega) only [hD5]
        _ = (t • I - A) * t ^ k.toNat • F k + (t ^ k.toNat • F (k - 1) - (t ^ k.toNat * t) • F k) := by
            simp only [hD1] at ⊢
            push_cast at ⊢
            linear_combination (norm := matrix_expand)
        _ = (t • I - A) * t ^ k.toNat • F k + (t ^ k.toNat • F (k - 1) - t ^ (k + 1).toNat • F k) := by linear_combination (norm := matrix_expand) s11_5_1 • F k
        _ = (t • I - A) * t ^ k.toNat • F k + (G k - t ^ (k + 1).toNat • F k) := by linear_combination (norm := matrix_expand) (-1 : ℂ) • s11_5_3
        _ = (t • I - A) * t ^ k.toNat • F k + (G k - G (k + 1)) := by linear_combination (norm := matrix_expand) (1 : ℂ) • s11_5_4
    -- 11.6. calculation
    have s11_6 : G 0 = O := by
      calc G 0 = t ^ 0 • F (0 - 1) := by simp (disch := omega) only [hD8, Int.reduceToNat]
        _ = t ^ 0 • O := by linear_combination (norm := matrix_expand) (1 : ℂ) • s4
        _ = O := by linear_combination (norm := matrix_expand)
    -- 11.7. calculation
    have s11_7 : G (n + 1) = O := by
      calc G (n + 1) = t ^ (n + 1).toNat • F (n + 1 - 1) := by simp (disch := omega) only [hD8]
        _ = t ^ (n + 1).toNat • F n := congrArg (fun u : ℤ => t ^ (n + 1).toNat • F u) s6
        _ = t ^ (n + 1).toNat • O := by linear_combination (norm := matrix_expand) (t ^ (n + 1).toNat : ℂ) • s5
        _ = O := by
            simp only [hD2] at s5 ⊢
            push_cast at s5 ⊢
            linear_combination (norm := matrix_expand)
    -- 11.8. proof
    have s11_8 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n - 1) → t ^ k.toNat • F k = t ^ k.toNat • B k := by
      intro k hK6
      have hK6_bounds := Finset.mem_Icc.mp hK6
      -- 11.8.1. D4, from K6
      have s11_8_1 : F k = B k := by simp (disch := omega) only [hD4, ↓ite_eq_left hK6]
      -- 11.8.2. algebra, from 7, 11.8.1
      linear_combination (norm := matrix_expand) (t ^ k.toNat : ℂ) • s11_8_1
    -- 11.9. mun:matrix-sum-last-complex d := n, from 7
    have s11_9 : (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • F k) + t ^ n.toNat • F n := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_last_complex (n := n) hH1 (d := n) hH1 (X := (fun k : ℤ => t ^ k.toNat • F k)) (Set.mapsTo_univ _ _))
    -- 11.10. mun:matrix-sum-termwise-complex a := 0, b := n − 1, from 1, 7, 11.8
    have s11_10 : (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • F k) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_termwise_complex (n := n) hH1 (a := (0 : ℤ)) (b := n - 1) (X := (fun k : ℤ => t ^ k.toNat • F k)) (Set.mapsTo_univ _ _) (Y := (fun k : ℤ => t ^ k.toNat • B k)) (Set.mapsTo_univ _ _) s11_8)
    -- 11.11. mun:matrix-sum-termwise-complex a := 0, b := n, from 7, 8, 11.1, 11.5
    have s11_11 : (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • C k) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t • I - A) * t ^ k.toNat • F k + (G k - G (k + 1)))) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_termwise_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) (X := (fun k : ℤ => t ^ k.toNat • C k)) (Set.mapsTo_univ _ _) (Y := (fun k : ℤ => (t • I - A) * t ^ k.toNat • F k + (G k - G (k + 1)))) (Set.mapsTo_univ _ _) s11_5)
    -- 11.12. mun:matrix-sum-add-complex a := 0, b := n, from 7, 11.1
    have s11_12 : (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t • I - A) * t ^ k.toNat • F k + (G k - G (k + 1)))) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t • I - A) * t ^ k.toNat • F k) + (∑ k ∈ Finset.Icc (0 : ℤ) n, (G k - G (k + 1))) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_add_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) (X := (fun k : ℤ => (t • I - A) * t ^ k.toNat • F k)) (Set.mapsTo_univ _ _) (Y := (fun k : ℤ => G k - G (k + 1))) (Set.mapsTo_univ _ _))
    -- 11.13. mun:matrix-sum-left-product-complex a := 0, b := n, M := t·I − A, from 7
    have s11_13 : (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t • I - A) * t ^ k.toNat • F k) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_left_product_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) (M := t • I - A) (X := (fun k : ℤ => t ^ k.toNat • F k)) (Set.mapsTo_univ _ _))
    -- 11.14. mun:matrix-sum-telescopes-complex n := n, a := 0, b := n
    have r188_1 : n + 1 ≥ 0 := by linarith only [hH1]
    have s11_14 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (G k - G (k + 1))) = G 0 - G (n + 1) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_telescopes_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) r188_1 (X := G) (Set.mapsTo_univ _ _))
    -- 11.15. calculation
    have s11_15 : (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • C k) = (t • I - A) * Matrix.adjugate (t • I - A) := by
      calc (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • C k) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t • I - A) * t ^ k.toNat • F k + (G k - G (k + 1)))) := s11_11
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t • I - A) * t ^ k.toNat • F k) + (∑ k ∈ Finset.Icc (0 : ℤ) n, (G k - G (k + 1))) := s11_12
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) + (∑ k ∈ Finset.Icc (0 : ℤ) n, (G k - G (k + 1))) := by linear_combination (norm := matrix_expand) (-1 : ℂ) • s11_13
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) + (G 0 - G (n + 1)) := by linear_combination (norm := matrix_expand) (1 : ℂ) • s11_14
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) + (O - G (n + 1)) := by linear_combination (norm := matrix_expand) (1 : ℂ) • s11_6
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) + (O - O) := by linear_combination (norm := matrix_expand) (-1 : ℂ) • s11_7
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • F k) := by linear_combination (norm := matrix_expand)
        _ = (t • I - A) * ((∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • F k) + t ^ n.toNat • F n) := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => (t • I - A) * Y) s11_9
        _ = (t • I - A) * ((∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • F k) + t ^ n.toNat • O) := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => ((t * t ^ n.toNat) • I - t ^ n.toNat • A) * Y) s5
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • F k) := by
            simp only [hD2] at s11_6 s11_7 s5 ⊢
            push_cast at s11_6 s11_7 s5 ⊢
            linear_combination (norm := matrix_expand)
        _ = (t • I - A) * (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => (t • I - A) * Y) s11_10
        _ = (t • I - A) * Matrix.adjugate (t • I - A) := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => (-t • I + A) * Y) s11_3
    -- 11.16. proof
    have s11_16 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → t ^ k.toNat • E k = (c k * t ^ k.toNat) • I := by
      intro k hK7
      have hK7_bounds := Finset.mem_Icc.mp hK7
      -- 11.16.1. calculation
      have r212_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact hK7
      calc t ^ k.toNat • E k = t ^ k.toNat • c k • I := by simp (disch := omega) only [hD6]
        _ = (c k * t ^ k.toNat) • I := by linear_combination (norm := matrix_expand)
    -- 11.17. mun:matrix-sum-termwise-complex a := 0, b := n, from H3, 9, 11.16
    have s11_17 : (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • E k) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat) • I) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_termwise_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) (X := (fun k : ℤ => t ^ k.toNat • E k)) (Set.mapsTo_univ _ _) (Y := (fun k : ℤ => (c k * t ^ k.toNat) • I)) (Set.mapsTo_univ _ _) s11_16)
    -- 11.18. mun:matrix-sum-of-multiples-complex a := 0, b := n, M := I
    have s11_18 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat) • I) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat : ℂ)) • I := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_of_multiples_complex (c := (fun k : ℤ => c k * t ^ k.toNat)) (n := n) hH1 (a := (0 : ℤ)) (b := n) (M := I))
    -- 11.19. calculation
    have s11_19 : (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • E k) = Matrix.det (t • I - A) • I := by
      calc (∑ k ∈ Finset.Icc (0 : ℤ) n, t ^ k.toNat • E k) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat) • I) := s11_17
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c k * t ^ k.toNat : ℂ)) • I := s11_18
        _ = Matrix.det (t • I - A) • I := by linear_combination (norm := matrix_expand) s11_4 • (-1 : ℂ) • I
    -- 11.20. transitivity, from 11.15, 11.2, 11.19
    exact Eq.trans (Eq.trans s11_15 s11_2) s11_19.symm
  -- 12. proof
  have s12 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → C k = E k := by
    intro k hK8
    have hK8_bounds := Finset.mem_Icc.mp hK8
    -- 12.1. thm:coefficients-of-equal-matrix-polynomials-complex d := n, X := C, Y := E, from D5, D6, K8, 8, 9, 11
    exact (Parley.Stdlib.Matrices.CoefficientsOfEqualMatrixPolynomialsComplex.coefficients_of_equal_matrix_polynomials_complex (n := n) hH1 (d := n) (le_of_lt hH1) (X := C) (Set.mapsTo_univ _ _) (Y := E) (Set.mapsTo_univ _ _) s11 (k := k) hK8)
  -- 13. proof
  have s13 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → c k • A ^ k.toNat = H k - H (k + 1) := by
    intro k hK9
    have hK9_bounds := Finset.mem_Icc.mp hK9
    -- 13.1. mun:matrix-power-step-complex m := k
    have s13_1 : A ^ (k + 1).toNat = A ^ k.toNat * A := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_power_step_complex (n := n) hH1 (A := A) (m := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK9).1))
    -- 13.2. instantiate k := k in line 12
    have r248_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact hK9
    have s13_2 : C k = E k := by exact (s12 k r248_1)
    -- 13.3. algebra
    have s13_3 : k + 1 - 1 = k := by ring1
    -- 13.4. D7, from K9
    have s13_4 : H k = A ^ k.toNat * F (k - 1) := by simp (disch := omega) only [hD7]
    -- 13.5. calculation
    have s13_5 : H (k + 1) = A ^ (k + 1).toNat * F k := by
      calc H (k + 1) = A ^ (k + 1).toNat * F (k + 1 - 1) := by simp (disch := omega) only [hD7]
        _ = A ^ (k + 1).toNat * F k := congrArg (fun t : ℤ => A ^ (k + 1).toNat * F t) s13_3
    -- 13.6. calculation
    have r263_1 : k ∈ Finset.Icc (0 : ℤ) n := by exact hK9
    calc c k • A ^ k.toNat = A ^ k.toNat * c k • I := by
          simp only [hD1] at ⊢
          push_cast at ⊢
          linear_combination (norm := matrix_expand)
      _ = A ^ k.toNat * E k := by simp (disch := omega) only [hD6]
      _ = A ^ k.toNat * C k := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => (-1 : ℂ) • A ^ k.toNat * Y) s13_2
      _ = A ^ k.toNat * (F (k - 1) - A * F k) := by simp (disch := omega) only [hD5]
      _ = A ^ k.toNat * F (k - 1) - A ^ (k + 1).toNat * F k := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => Y * F k) s13_1
      _ = H k - A ^ (k + 1).toNat * F k := by linear_combination (norm := matrix_expand) (-1 : ℂ) • s13_4
      _ = H k - H (k + 1) := by linear_combination (norm := matrix_expand) (1 : ℂ) • s13_5
  -- 14. calculation
  have s14 : H 0 = O := by
    calc H 0 = A ^ 0 * F (0 - 1) := by simp (disch := omega) only [hD7, Int.reduceToNat]
      _ = A ^ 0 * O := by linear_combination (norm := matrix_expand) (1 : ℂ) • s4
      _ = O := by linear_combination (norm := matrix_expand)
  -- 15. calculation
  have s15 : H (n + 1) = O := by
    calc H (n + 1) = A ^ (n + 1).toNat * F (n + 1 - 1) := by simp (disch := omega) only [hD7]
      _ = A ^ (n + 1).toNat * F n := congrArg (fun t : ℤ => A ^ (n + 1).toNat * F t) s6
      _ = A ^ (n + 1).toNat * O := by linear_combination (norm := matrix_expand) congrArg (fun Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => A ^ (n + 1).toNat * Y) s5
      _ = O := by
          simp only [hD2] at s5 ⊢
          push_cast at s5 ⊢
          linear_combination (norm := matrix_expand)
  -- 16. mun:matrix-sum-termwise-complex a := 0, b := n, from H3, 10, 13
  have s16 : (∑ k ∈ Finset.Icc (0 : ℤ) n, c k • A ^ k.toNat) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (H k - H (k + 1))) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_termwise_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) (X := (fun k : ℤ => c k • A ^ k.toNat)) (Set.mapsTo_univ _ _) (Y := (fun k : ℤ => H k - H (k + 1))) (Set.mapsTo_univ _ _) s13)
  -- 17. mun:matrix-sum-telescopes-complex n := n, a := 0, b := n
  have r291_1 : n + 1 ≥ 0 := by linarith only [hH1]
  have s17 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (H k - H (k + 1))) = H 0 - H (n + 1) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_telescopes_complex (n := n) hH1 (a := (0 : ℤ)) (b := n) r291_1 (X := H) (Set.mapsTo_univ _ _))
  -- 18. calculation
  calc (∑ k ∈ Finset.Icc (0 : ℤ) n, c k • A ^ k.toNat) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (H k - H (k + 1))) := s16
    _ = H 0 - H (n + 1) := s17
    _ = O - H (n + 1) := by linear_combination (norm := matrix_expand) (1 : ℂ) • s14
    _ = O - O := by linear_combination (norm := matrix_expand) (-1 : ℂ) • s15
    _ = O := by
        simp only [hD2] at s14 s15 ⊢
        push_cast at s14 s15 ⊢
        linear_combination (norm := matrix_expand)

end Parley.Proofs.Wiedijk.CayleyHamilton.CayleyHamilton
