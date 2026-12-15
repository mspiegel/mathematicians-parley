module

public import Matrices
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Matrices
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Matrices.DeterminantOfALinearMatrix
public import Parley.Stdlib.Matrices.EntrywisePolynomial

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.AdjugateOfACharacteristicMatrix

theorem adjugate_of_a_characteristic_matrix (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    (∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ, Set.MapsTo B (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) ∧ (∀ t : ℝ, Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k))) := by
  set M : ℝ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ := fun t : ℝ => Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) with hD1
  -- 1. membership, from D1
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo M (Set.univ : Set ℝ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := M) (X := (Set.univ : Set ℝ)) (Y := (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (by intro x _; exact Set.mem_univ _))
  -- 3. mun:nat-minus-one
  have s3 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) hH1)
  -- 4. inequalities, from H1
  have s4 : 1 ≤ n := by linarith only [hH1]
  -- 5. mun:le-cases x := 1, y := n, from 4
  have s5 : 1 < n ∨ 1 = n := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := n))).mp s4
  -- 6. cases, from 5
  rcases s5 with hC1 | hC2
  · skip
    -- 6.1. mun:integer-step m := 1, from C1
    have s6_1 : 1 + 1 ≤ n := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (1 : ℤ)) (n := n) hC1)
    -- 6.2. inequalities, from 6.1
    have s6_2 : n ≥ 2 := by linarith only [s6_1]
    -- 6.3. inequalities, from C1
    have s6_3 : 0 < n - 1 := by linarith only [hC1]
    -- 6.4. mun:pos-int-nat m := n − 1, from 6.3
    have s6_4 : 0 < n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := n - 1) s6_3)
    -- 6.5. proof
    have s6_5 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 n → (∃ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, LeanBridges.Matrices.entry (M t) i j = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (c k * t ^ k.toNat : ℝ))))) := by
      intro i hK1
      have hK1_bounds := Finset.mem_Icc.mp hK1
      intro j hK2
      have hK2_bounds := Finset.mem_Icc.mp hK2
      -- 6.5.1. thm:determinant-of-a-linear-matrix m := n − 1, P := the n × n identity matrix with row j and column i removed, Q := A with row j and column i removed, from 6.4
      have r1436_1 : n ≥ 2 := by exact s6_2
      have s6_5_1 : ∃ g : ℤ → ℝ, Set.MapsTo g (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, Matrix.det (t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) j i - LeanBridges.Matrices.minor A j i) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (g k * t ^ k.toNat : ℝ))) := by exact (Parley.Stdlib.Matrices.DeterminantOfALinearMatrix.determinant_of_a_linear_matrix (m := n - 1) s6_4 (P := LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) j i) (Q := LeanBridges.Matrices.minor A j i))
      -- 6.5.2. obtain g from line 6.5.1
      obtain ⟨g, _, s6_5_2⟩ := s6_5_1
      set c : ℤ → ℝ := fun k : ℤ => (-1) ^ (i + j).toNat * g k with hD2
      -- 6.5.3. membership, from D2, 6.5.2
      -- 6.5.4. mun:function-into, from 6.5.3
      -- 6.5.5. proof
      have s6_5_5 : ∀ t : ℝ, LeanBridges.Matrices.entry (M t) i j = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (c k * t ^ k.toNat : ℝ)) := by
        intro t
        -- 6.5.5.1. instantiate t := t in line 6.5.2
        have r1457_1 : n ≥ 2 := by exact s6_2
        have s6_5_5_1 : Matrix.det (t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) j i - LeanBridges.Matrices.minor A j i) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (g k * t ^ k.toNat : ℝ)) := by exact (s6_5_2 t)
        -- 6.5.5.2. proof
        have s6_5_5_2 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n - 1) → (-1) ^ (i + j).toNat * (g k * t ^ k.toNat) = c k * t ^ k.toNat := by
          intro k hK4
          have hK4_bounds := Finset.mem_Icc.mp hK4
          -- 6.5.5.2.1. mun:function-value f := g, from K4, 6.5.2
          -- 6.5.5.2.2. calculation
          have r1468_1 : k ∈ Finset.Icc (0 : ℤ) (n - 1) := by exact hK4
          calc (-1) ^ (i + j).toNat * (g k * t ^ k.toNat) = (-1) ^ (i + j).toNat * g k * t ^ k.toNat := by ring1
            _ = c k * t ^ k.toNat := by simp (disch := omega) only [hD2]
        -- 6.5.5.3. proof
        -- what this block shows, Lean's types give
        -- 6.5.5.4. mun:minor-of-a-combination c := t, X := the n × n identity matrix, Y := A, i := j, j := i, from K1, K2
        have r1484_1 : n ≥ 2 := by exact s6_2
        have s6_5_5_4 : LeanBridges.Matrices.minor (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) j i = t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) j i - LeanBridges.Matrices.minor A j i := by exact (Parley.Items.Stdlib.Matrices.mun_minor_of_a_combination (n := n) hH1 (c := t) (X := (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) (Y := A) (i := j) hK2 (j := i) hK1 r1484_1)
        -- 6.5.5.5. calculation
        have r1488_1 : n ≥ 2 := by exact s6_2
        calc LeanBridges.Matrices.entry (M t) i j = LeanBridges.Matrices.entry (Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A)) i j := by simp (disch := omega) only [hD1]
          _ = (-1) ^ (i + j).toNat * Matrix.det (LeanBridges.Matrices.minor (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) j i) := by exact (Parley.Items.Stdlib.Matrices.def_adjugate_2 (n := n) hH1 (A := t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) (i := i) hK1 (j := j) hK2) r1488_1
          _ = (-1) ^ (i + j).toNat * Matrix.det (t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) j i - LeanBridges.Matrices.minor A j i) := congrArg (fun u : Matrix (Finset.Icc (1 : ℤ) (n - 1)) (Finset.Icc (1 : ℤ) (n - 1)) ℝ => (-1) ^ (i + j).toNat * Matrix.det u) s6_5_5_4
          _ = (-1) ^ (i + j).toNat * (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (g k * t ^ k.toNat : ℝ)) := congrArg (fun u : ℝ => (-1) ^ (i + j).toNat * u) s6_5_5_1
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), ((-1) ^ (i + j).toNat * (g k * t ^ k.toNat) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun k : ℤ => g k * t ^ k.toNat)) (a := (0 : ℤ)) (b := n - 1) (c := ((-1) ^ (i + j).toNat : ℝ)))
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (c k * t ^ k.toNat : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (-1) ^ (i + j).toNat * (g k * t ^ k.toNat))) (u := (fun k : ℤ => c k * t ^ k.toNat)) (a := (0 : ℤ)) (b := n - 1) s6_5_5_2)
      -- 6.5.6. exhibit, from 6.5.4, 6.5.5
      exact ⟨c, Set.mapsTo_univ _ _, s6_5_5⟩
    -- 6.6. thm:entrywise-polynomial d := n − 1, from 2, 3, 6.5
    have s6_6 : ∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ, Set.MapsTo B (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) ∧ (∀ t : ℝ, M t = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k)) := by exact (Parley.Stdlib.Matrices.EntrywisePolynomial.entrywise_polynomial (n := n) hH1 (d := n - 1) s3 (M := M) (Set.mapsTo_univ _ _) s6_5)
    -- 6.7. obtain B from line 6.6
    obtain ⟨B, s6_7a, s6_7b⟩ := s6_6
    -- 6.8. proof
    have s6_8 : ∀ t : ℝ, Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by
      intro t
      -- 6.8.1. calculation
      calc Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) = M t := by simp (disch := omega) only [hD1]
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by exact (s6_7b t)
    -- 6.9. exhibit, from 6.7, 6.8
    exact ⟨B, Set.mapsTo_univ _ _, s6_8⟩
  · skip
    -- 6.10. algebra, from C2
    have s6_10 : n - 1 = 0 := by linear_combination (-1) * hC2
    set E : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ := fun k : ℤ => (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) with hD3
    -- 6.11. membership, from D3
    -- 6.12. mun:function-into, from 6.11
    have s6_12 : Set.MapsTo E (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := E) (X := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (Y := (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (by intro x _; exact Set.mem_univ _))
    -- 6.13. proof
    have s6_13 : ∀ t : ℝ, Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • E k) := by
      intro t
      -- 6.13.1. proof
      have s6_13_1 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n - 1) → t ^ k.toNat • E k = t ^ k.toNat • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) := by
        intro k hK8
        have hK8_bounds := Finset.mem_Icc.mp hK8
        -- 6.13.1.1. D3, from K8
        have s6_13_1_1 : E k = (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) := by simp (disch := omega) only [hD3]
        -- 6.13.1.2. substitute line 6.13.1.1
        exact congrArg (fun u : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ => t ^ k.toNat • u) s6_13_1_1
      -- 6.13.2. proof
      -- what this block shows, Lean's types give
      -- 6.13.3. proof
      -- what this block shows, Lean's types give
      -- 6.13.4. calculation
      have s6_13_4 : (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t ^ k.toNat : ℝ)) = 1 := by
        calc (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (t ^ k.toNat : ℝ)) := by (have h := congrArg (fun u : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) u, (t ^ k.toNat : ℝ)) s6_10; push_cast at h ⊢; exact_mod_cast h)
          _ = t ^ 0 := by
              have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (t ^ b.toNat : ℝ)) = t ^ 0 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => t ^ k.toNat)) (a := (0 : ℤ))))
              exact hI
          _ = 1 := by ring1
      -- 6.13.5. calculation
      calc Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A) = (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) := by exact (Parley.Items.Stdlib.Matrices.def_adjugate_1 (n := n) hH1 (A := t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) - A)) hC2.symm
        _ = (1 : ℝ) • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) := by linear_combination (norm := matrix_expand)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t ^ k.toNat : ℝ)) • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) := by (have h := congrArg (fun u : ℝ => u • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) s6_13_4.symm; push_cast at h ⊢; exact_mod_cast h)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)) := by (have h := (Parley.Items.Stdlib.Matrices.mun_matrix_sum_of_multiples (c := (fun k : ℤ => t ^ k)) (n := n) hH1 (a := (0 : ℤ)) (b := n - 1) (M := (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))); have hb1 : ∀ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k = t ^ (k).toNat := fun k hk => parley_zpow_toNat (t) (k) (by linarith [(Finset.mem_Icc.mp hk).1]); have hb2 : ∀ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k = t ^ (k).toNat := fun k hk => parley_zpow_toNat (t) (k) (by linarith [(Finset.mem_Icc.mp hk).1]); simp +contextual only [hb1, hb2] at h ⊢; exact_mod_cast h.symm)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • E k) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_termwise (n := n) hH1 (a := (0 : ℤ)) (b := n - 1) (X := (fun k : ℤ => t ^ k.toNat • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (Set.mapsTo_univ _ _) (Y := (fun k : ℤ => t ^ k.toNat • E k)) (Set.mapsTo_univ _ _) (fun k h_k => (s6_13_1 k h_k).symm))
    -- 6.14. exhibit, from 6.12, 6.13
    exact ⟨E, Set.mapsTo_univ _ _, s6_13⟩

end Parley.Stdlib.Matrices.AdjugateOfACharacteristicMatrix
