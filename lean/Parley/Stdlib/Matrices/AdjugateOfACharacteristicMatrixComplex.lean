module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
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
public import Parley.Stdlib.Matrices.DeterminantOfALinearMatrixComplex
public import Parley.Stdlib.Matrices.EntrywisePolynomialComplex

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.AdjugateOfACharacteristicMatrixComplex

theorem adjugate_of_a_characteristic_matrix_complex (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    (∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ t : ℂ, Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k))) := by
  set M : ℂ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun t : ℂ => Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) with hD1
  -- 1. membership, from D1
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo M (Set.univ : Set ℂ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := M) (X := (Set.univ : Set ℂ)) (Y := (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (by intro x _; exact Set.mem_univ _))
  -- 3. mun:nat-minus-one
  have s3 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) hH1)
  -- 4. proof
  have s4 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 n → (∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, LeanBridges.Matrices.entry (M t) i j = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (c k * t ^ k.toNat : ℂ))))) := by
    intro i hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    intro j hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 4.1. thm:determinant-of-a-linear-matrix-complex m := n − 1, P := the n × n identity matrix with row j and column i removed, Q := A with row j and column i removed, from 3
    have s4_1 : ∃ g : ℤ → ℂ, Set.MapsTo g (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, Matrix.det (t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) j i - LeanBridges.Matrices.minor A j i) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (g k * t ^ k.toNat : ℂ))) := by exact (Parley.Stdlib.Matrices.DeterminantOfALinearMatrixComplex.determinant_of_a_linear_matrix_complex (m := n - 1) s3 (P := LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) j i) (Q := LeanBridges.Matrices.minor A j i))
    -- 4.2. obtain g from line 4.1
    obtain ⟨g, _, s4_2⟩ := s4_1
    set c : ℤ → ℂ := fun k : ℤ => (-1) ^ (i + j).toNat * g k with hD2
    -- 4.3. membership, from D2, 4.2
    -- 4.4. mun:function-into, from 4.3
    -- 4.5. proof
    have s4_5 : ∀ t : ℂ, LeanBridges.Matrices.entry (M t) i j = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (c k * t ^ k.toNat : ℂ)) := by
      intro t
      -- 4.5.1. instantiate t := t in line 4.2
      have s4_5_1 : Matrix.det (t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) j i - LeanBridges.Matrices.minor A j i) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (g k * t ^ k.toNat : ℂ)) := by exact (s4_2 t)
      -- 4.5.2. proof
      have s4_5_2 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n - 1) → (-1) ^ (i + j).toNat * (g k * t ^ k.toNat) = c k * t ^ k.toNat := by
        intro k hK4
        have hK4_bounds := Finset.mem_Icc.mp hK4
        -- 4.5.2.1. mun:function-value f := g, from K4, 4.2
        -- 4.5.2.2. calculation
        have r1557_1 : k ∈ Finset.Icc (0 : ℤ) (n - 1) := by exact hK4
        calc (-1) ^ (i + j).toNat * (g k * t ^ k.toNat) = (-1) ^ (i + j).toNat * g k * t ^ k.toNat := by ring1
          _ = c k * t ^ k.toNat := by simp (disch := omega) only [hD2]
      -- 4.5.3. proof
      -- what this block shows, Lean's types give
      -- 4.5.4. mun:minor-of-a-combination-complex c := t, X := the n × n identity matrix, Y := A, i := j, j := i, from K1, K2
      have s4_5_4 : LeanBridges.Matrices.minor (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) j i = t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) j i - LeanBridges.Matrices.minor A j i := by exact (Parley.Items.Stdlib.Matrices.mun_minor_of_a_combination_complex (n := n) hH1 (c := t) (X := (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) (Y := A) (i := j) hK2 (j := i) hK1)
      -- 4.5.5. calculation
      calc LeanBridges.Matrices.entry (M t) i j = LeanBridges.Matrices.entry (Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A)) i j := by simp (disch := omega) only [hD1]
        _ = (-1) ^ (i + j).toNat * Matrix.det (LeanBridges.Matrices.minor (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) j i) := by exact (Parley.Items.Stdlib.Matrices.def_adjugate_complex (n := n) hH1 (A := t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) (i := i) hK1 (j := j) hK2)
        _ = (-1) ^ (i + j).toNat * Matrix.det (t • LeanBridges.Matrices.minor (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) j i - LeanBridges.Matrices.minor A j i) := congrArg (fun u : Matrix (Finset.Icc (1 : ℤ) (n - 1)) (Finset.Icc (1 : ℤ) (n - 1)) ℂ => (-1) ^ (i + j).toNat * Matrix.det u) s4_5_4
        _ = (-1) ^ (i + j).toNat * (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (g k * t ^ k.toNat : ℂ)) := congrArg (fun u : ℂ => (-1) ^ (i + j).toNat * u) s4_5_1
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), ((-1) ^ (i + j).toNat * (g k * t ^ k.toNat) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := (fun k : ℤ => g k * t ^ k.toNat)) (a := (0 : ℤ)) (b := n - 1) (c := ((-1) ^ (i + j).toNat : ℂ)))
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (c k * t ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => (-1) ^ (i + j).toNat * (g k * t ^ k.toNat))) (u := (fun k : ℤ => c k * t ^ k.toNat)) (a := (0 : ℤ)) (b := n - 1) s4_5_2)
    -- 4.6. exhibit, from 4.4, 4.5
    exact ⟨c, Set.mapsTo_univ _ _, s4_5⟩
  -- 5. thm:entrywise-polynomial-complex d := n − 1, from 2, 3, 4
  have s5 : ∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo B (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ t : ℂ, M t = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k)) := by exact (Parley.Stdlib.Matrices.EntrywisePolynomialComplex.entrywise_polynomial_complex (n := n) hH1 (d := n - 1) s3 (M := M) (Set.mapsTo_univ _ _) s4)
  -- 6. obtain B from line 5
  obtain ⟨B, s6a, s6b⟩ := s5
  -- 7. proof
  have s7 : ∀ t : ℂ, Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by
    intro t
    -- 7.1. calculation
    calc Matrix.adjugate (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A) = M t := by simp (disch := omega) only [hD1]
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k) := by exact (s6b t)
  -- 8. exhibit, from 6, 7
  exact ⟨B, Set.mapsTo_univ _ _, s7⟩

end Parley.Stdlib.Matrices.AdjugateOfACharacteristicMatrixComplex
