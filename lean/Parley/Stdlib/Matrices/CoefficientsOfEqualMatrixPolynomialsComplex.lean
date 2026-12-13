module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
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
public import Parley.Items.Stdlib.Polynomials
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.CoefficientsOfEqualMatrixPolynomialsComplex

theorem coefficients_of_equal_matrix_polynomials_complex (n : ℤ) (hH1 : 0 < n) (d : ℤ) (hH2 : 0 ≤ d) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hH3 : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hH4 : Set.MapsTo Y (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (hH5 : ∀ t : ℂ, (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • X m) = (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • Y m)) (k : ℤ) (hH6 : k ∈ Finset.Icc (0 : ℤ) d) :
    X k = Y k := by
  -- 1. proof
  have s1 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 n → LeanBridges.Matrices.entry (X k) i j = LeanBridges.Matrices.entry (Y k) i j) := by
    intro i hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    intro j hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    set p : ℤ → ℂ := fun m : ℤ => LeanBridges.Matrices.entry (X m) i j with hD1
    set q : ℤ → ℂ := fun m : ℤ => LeanBridges.Matrices.entry (Y m) i j with hD2
    -- 1.1. membership, from D1
    -- 1.2. mun:function-into, from 1.1
    -- 1.3. membership, from D2
    -- 1.4. mun:function-into, from 1.3
    -- 1.5. proof
    have s1_5 : ∀ t : ℂ, (∑ m ∈ Finset.Icc (0 : ℤ) d, (p m * t ^ m.toNat : ℂ)) = (∑ m ∈ Finset.Icc (0 : ℤ) d, (q m * t ^ m.toNat : ℂ)) := by
      intro t
      -- 1.5.1. proof
      have s1_5_1 : ∀ m : ℤ, m ∈ Finset.Icc 0 d → p m * t ^ m.toNat = t ^ m.toNat * LeanBridges.Matrices.entry (X m) i j := by
        intro m hK4
        have hK4_bounds := Finset.mem_Icc.mp hK4
        -- 1.5.1.1. mun:function-value f := p, from K4, 1.2
        -- 1.5.1.2. calculation
        have r1749_1 : m ∈ Finset.Icc (0 : ℤ) d := by exact hK4
        calc p m * t ^ m.toNat = t ^ m.toNat * p m := by ring1
          _ = t ^ m.toNat * LeanBridges.Matrices.entry (X m) i j := by simp (disch := omega) only [hD1]
      -- 1.5.2. proof
      have s1_5_2 : ∀ m : ℤ, m ∈ Finset.Icc 0 d → q m * t ^ m.toNat = t ^ m.toNat * LeanBridges.Matrices.entry (Y m) i j := by
        intro m hK5
        have hK5_bounds := Finset.mem_Icc.mp hK5
        -- 1.5.2.1. mun:function-value f := q, from K5, 1.4
        -- 1.5.2.2. calculation
        have r1762_1 : m ∈ Finset.Icc (0 : ℤ) d := by exact hK5
        calc q m * t ^ m.toNat = t ^ m.toNat * q m := by ring1
          _ = t ^ m.toNat * LeanBridges.Matrices.entry (Y m) i j := by simp (disch := omega) only [hD2]
      -- 1.5.3. membership, from 1.2
      -- 1.5.4. membership, from 1.4
      -- 1.5.5. instantiate t := t in H5
      have s1_5_5 : (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • X m) = (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • Y m) := by exact (hH5 t)
      -- 1.5.6. calculation
      calc (∑ m ∈ Finset.Icc (0 : ℤ) d, (p m * t ^ m.toNat : ℂ)) = (∑ m ∈ Finset.Icc (0 : ℤ) d, (t ^ m.toNat * LeanBridges.Matrices.entry (X m) i j : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun m : ℤ => p m * t ^ m.toNat)) (u := (fun m : ℤ => t ^ m.toNat * LeanBridges.Matrices.entry (X m) i j)) (a := (0 : ℤ)) (b := d) s1_5_1)
        _ = LeanBridges.Matrices.entry (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • X m) i j := by
            have hI : LeanBridges.Matrices.entry (∑ k ∈ Finset.Icc (0 : ℤ) d, t ^ k.toNat • X k) i j = (∑ k ∈ Finset.Icc (0 : ℤ) d, (t ^ k.toNat * LeanBridges.Matrices.entry (X k) i j : ℂ)) := by exact ((Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum_of_multiples_complex (c := (fun m : ℤ => t ^ m.toNat)) (n := n) hH1 (a := (0 : ℤ)) (b := d) (X := X) (Set.mapsTo_univ _ _) (i := i) hK1 (j := j) hK2))
            exact hI.symm
        _ = LeanBridges.Matrices.entry (∑ m ∈ Finset.Icc (0 : ℤ) d, t ^ m.toNat • Y m) i j := congrArg (fun u : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => LeanBridges.Matrices.entry u i j) s1_5_5
        _ = (∑ m ∈ Finset.Icc (0 : ℤ) d, (t ^ m.toNat * LeanBridges.Matrices.entry (Y m) i j : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum_of_multiples_complex (c := (fun m : ℤ => t ^ m.toNat)) (n := n) hH1 (a := (0 : ℤ)) (b := d) (X := Y) (Set.mapsTo_univ _ _) (i := i) hK1 (j := j) hK2)
        _ = (∑ m ∈ Finset.Icc (0 : ℤ) d, (q m * t ^ m.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun m : ℤ => t ^ m.toNat * LeanBridges.Matrices.entry (Y m) i j)) (u := (fun m : ℤ => q m * t ^ m.toNat)) (a := (0 : ℤ)) (b := d) (fun m h_m => (s1_5_2 m h_m).symm))
    -- 1.6. thm:coefficients-of-equal-polynomials-complex a := p, b := q, from H6, 1.2, 1.4, 1.5
    have s1_6 : p k = q k := by exact (Parley.Items.Stdlib.Polynomials.thm_coefficients_of_equal_polynomials_complex (a := p) (b := q) (d := d) hH2 s1_5 (k := k) hH6)
    -- 1.7. calculation
    have r1788_1 : k ∈ Finset.Icc (0 : ℤ) d := by exact hH6
    calc LeanBridges.Matrices.entry (X k) i j = p k := by simp (disch := omega) only [hD1]
      _ = q k := congrArg (fun t : ℂ => t) s1_6
      _ = LeanBridges.Matrices.entry (Y k) i j := by simp (disch := omega) only [hD2]
  -- 2. mun:matrices-equal-by-entries-complex m := n, X := X(k), Y := Y(k), from 1
  exact (Parley.Items.Stdlib.Matrices.mun_matrices_equal_by_entries_complex (n := n) hH1 (m := n) hH1 (X := X k) (Y := Y k) s1)

end Parley.Stdlib.Matrices.CoefficientsOfEqualMatrixPolynomialsComplex
