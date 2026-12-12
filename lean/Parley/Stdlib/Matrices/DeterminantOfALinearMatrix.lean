module

public import Functions
public import Matrices
public import Sets
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Matrices
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Polynomials.ProductOfLinearFactors

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.DeterminantOfALinearMatrix

theorem determinant_of_a_linear_matrix (m : ℤ) (hH1 : 0 ≤ m) (P : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) m) ℂ) (Q : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) m) ℂ) :
    (∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, Matrix.det (t • P - Q) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)))) := by
  -- 1. mun:permutations-finite n := m
  have s1 : (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)).Finite := by exact (Parley.Items.Stdlib.Matrices.mun_permutations_finite (n := m) hH1)
  -- 2. proof
  have s2 : ∀ t : ℂ, ∀ τ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ), True := by
    intro t
    intro τ hK2
    -- 2.1. mun:sign-complex n := m, σ := τ, from K2
    -- 2.2. proof
    -- what this block shows, Lean's types give
    -- 2.3. mun:product-complex a := 1, b := m, from 2.2
    -- 2.4. membership, from 2.1, 2.3
    exact trivial
  -- 3. induction on Y starting at ∅
  have r64_1 : (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)).Finite := by exact s1
  have s3 : ∀ Y ∈ 𝒫 (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)), ∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∑ᶠ τ ∈ Y, ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ))) := by
    refine LeanBridges.Sets.subset_induction s1 ?_ ?_
    · skip
      set z : ℤ → ℂ := fun k : ℤ => (0 : ℂ) with hD1
      -- 3.1. membership, from D1
      -- 3.2. mun:function-into, from 3.1
      -- 3.3. proof
      have s3_3 : ∀ t : ℂ, (∑ᶠ τ ∈ (∅ : Set (↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ)), ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (z k * t ^ k.toNat : ℂ)) := by
        intro t
        -- 3.3.1. proof
        have s3_3_1 : ∀ k : ℤ, k ∈ Finset.Icc 0 m → z k * t ^ k.toNat = 0 := by
          intro k hK5
          have hK5_bounds := Finset.mem_Icc.mp hK5
          -- 3.3.1.1. D1, from K5
          have s3_3_1_1 : z k = 0 := by simp (disch := omega) only [hD1]
          -- 3.3.1.2. calculation
          calc z k * t ^ k.toNat = 0 * t ^ k.toNat := congrArg (fun u : ℂ => u * t ^ k.toNat) s3_3_1_1
            _ = 0 := by ring1
        -- 3.3.2. proof
        -- what this block shows, Lean's types give
        -- 3.3.3. instantiate t := t in line 2
        have s3_3_3 : ∀ τ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ), True := by intro τ h_τ; exact (s2 t τ h_τ)
        -- 3.3.4. calculation
        have r108_1 : 0 ≤ m := by linarith only [hH1]
        calc (∑ᶠ τ ∈ (∅ : Set (↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ)), ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = 0 := by exact (Parley.Items.Stdlib.Sums.mun_sum_empty_set_complex (X := LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) (t := (fun τ : ↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ => (LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)))))
          _ = ((m : ℂ) - 0 + 1) * 0 := by ring_nf
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (0 : ℂ)) := by
              have hI : (∑ k ∈ Finset.Icc (0 : ℤ) m, (0 : ℂ)) = ((m : ℂ) - 0 + 1) * 0 := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_constant (a := (0 : ℤ)) (b := m) r108_1 (c := (0 : ℂ)))); push_cast at h ⊢; exact h)
              exact hI.symm
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (z k * t ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => (0 : ℂ))) (u := (fun k : ℤ => z k * t ^ k.toNat)) (a := (0 : ℤ)) (b := m) (fun k h_k => (s3_3_1 k h_k).symm))
      -- 3.4. exhibit, from 3.2, 3.3
      exact ⟨z, Set.mapsTo_univ _ _, s3_3⟩
    · intro Y hK hIH
      intro a hK7
      -- 3.5. def:difference u := a, Y := the permutations of {1, …, m}, Z := Y, from K7
      have s3_5 : a ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ) ∧ ¬ a ∈ Y := ⟨by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) (Z := Y) (u := a))).mp hK7).1, by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) (Z := Y) (u := a))).mp hK7).2⟩
      -- 3.6. mun:finite-part, from K, 1
      have s3_6 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := Y) s1 hK)
      -- 3.7. obtain c from IH
      obtain ⟨c, _, s3_7⟩ := hIH
      -- 3.8. proof
      have s3_8 : ∀ x : ℤ, x ∈ Finset.Icc 1 m → LeanBridges.Functions.valueOf a x ∈ Finset.Icc (1 : ℤ) m := by
        intro x hK8
        have hK8_bounds := Finset.mem_Icc.mp hK8
        -- 3.8.1. mun:permutation-value n := m, σ := a, from K8, 3.5
        exact (Parley.Items.Stdlib.Matrices.mun_permutation_value (n := m) hH1 (σ := a) s3_5.1 (x := x) hK8)
      set p : ℤ → ℂ := fun x : ℤ => LeanBridges.Matrices.entry P x (LeanBridges.Functions.valueOf a x) with hD2
      set q : ℤ → ℂ := fun x : ℤ => LeanBridges.Matrices.entry Q x (LeanBridges.Functions.valueOf a x) with hD3
      -- 3.9. membership, from D2
      -- 3.10. mun:function-into, from 3.9
      -- 3.11. membership, from D3
      -- 3.12. mun:function-into, from 3.11
      -- 3.13. thm:product-of-linear-factors, from 3.10, 3.12
      have s3_13 : ∃ g : ℤ → ℂ, Set.MapsTo g (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) m, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (g k * t ^ k.toNat : ℂ))) := by exact (Parley.Stdlib.Polynomials.ProductOfLinearFactors.product_of_linear_factors (m := m) hH1 (p := p) (q := q))
      -- 3.14. obtain g from line 3.13
      obtain ⟨g, _, s3_14⟩ := s3_13
      -- 3.15. mun:sign-complex n := m, σ := a, from 3.5
      set d : ℤ → ℂ := fun k : ℤ => c k + (LeanBridges.Functions.sgn a : ℂ) * g k with hD4
      -- 3.16. membership, from D4, 3.7, 3.14, 3.15
      -- 3.17. mun:function-into, from 3.16
      -- 3.18. proof
      have s3_18 : ∀ t : ℂ, (∑ᶠ τ ∈ (Y ∪ ({a} : Set (↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ))), ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (d k * t ^ k.toNat : ℂ)) := by
        intro t
        -- 3.18.1. instantiate t := t in line 3.7
        have s3_18_1 : (∑ᶠ τ ∈ Y, ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) := by exact (s3_7 t)
        -- 3.18.2. instantiate t := t in line 3.14
        have s3_18_2 : (∏ x ∈ Finset.Icc (1 : ℤ) m, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (g k * t ^ k.toNat : ℂ)) := by exact (s3_14 t)
        -- 3.18.3. proof
        have s3_18_3 : ∀ x : ℤ, x ∈ Finset.Icc 1 m → LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x) = t * p x - q x := by
          intro x hK10
          have hK10_bounds := Finset.mem_Icc.mp hK10
          -- 3.18.3.1. inequalities, from K10
          have s3_18_3_1 : 0 < m := by linarith only [(Finset.mem_Icc.mp hK10).1, (Finset.mem_Icc.mp hK10).2]
          -- 3.18.3.2. mun:pos-int-nat, from 3.18.3.1
          have s3_18_3_2 : 0 < m := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := m) s3_18_3_1)
          -- 3.18.3.3. instantiate x := x in line 3.8, from K10
          have s3_18_3_3 : LeanBridges.Functions.valueOf a x ∈ Finset.Icc (1 : ℤ) m := by exact (s3_8 x hK10)
          -- 3.18.3.4. D2, from K10
          have s3_18_3_4 : p x = LeanBridges.Matrices.entry P x (LeanBridges.Functions.valueOf a x) := by simp (disch := omega) only [hD2]
          -- 3.18.3.5. D3, from K10
          have s3_18_3_5 : q x = LeanBridges.Matrices.entry Q x (LeanBridges.Functions.valueOf a x) := by simp (disch := omega) only [hD3]
          -- 3.18.3.6. calculation
          calc LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x) = t * LeanBridges.Matrices.entry P x (LeanBridges.Functions.valueOf a x) - LeanBridges.Matrices.entry Q x (LeanBridges.Functions.valueOf a x) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_combination (n := m) s3_18_3_2 (m := m) s3_18_3_2 (c := t) (X := P) (Y := Q) (i := x) hK10 (j := LeanBridges.Functions.valueOf a x) s3_18_3_3)
            _ = t * p x - LeanBridges.Matrices.entry Q x (LeanBridges.Functions.valueOf a x) := congrArg (fun u : ℂ => t * u - LeanBridges.Matrices.entry Q x (LeanBridges.Functions.valueOf a x)) s3_18_3_4.symm
            _ = t * p x - q x := congrArg (fun u : ℂ => t * p x - u) s3_18_3_5.symm
        -- 3.18.4. instantiate t := t in line 2
        have s3_18_4 : ∀ τ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ), True := by intro τ h_τ; exact (s2 t τ h_τ)
        -- 3.18.5. mun:product-termwise a := 1, b := m, from 3.18.3
        have s3_18_5 : (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x) : ℂ)) = (∏ x ∈ Finset.Icc (1 : ℤ) m, (t * p x - q x : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_product_termwise (t := (fun x : ℤ => LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x))) (u := (fun x : ℤ => t * p x - q x)) (X := Set.univ) (Z := Set.univ) (Y := Set.univ) (W := Set.univ) (a := (1 : ℤ)) (b := m) s3_18_3 (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
        -- 3.18.6. mun:sum-scaled-complex a := 0, b := m, c := sgn(a), from 3.15
        have s3_18_6 : (LeanBridges.Functions.sgn a : ℂ) * (∑ k ∈ Finset.Icc (0 : ℤ) m, (g k * t ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := (fun k : ℤ => g k * t ^ k.toNat)) (a := (0 : ℤ)) (b := m) (c := (LeanBridges.Functions.sgn a : ℂ)))
        -- 3.18.7. proof
        have s3_18_7 : ∀ k : ℤ, k ∈ Finset.Icc 0 m → c k * t ^ k.toNat + (LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat) = d k * t ^ k.toNat := by
          intro k hK11
          have hK11_bounds := Finset.mem_Icc.mp hK11
          -- 3.18.7.1. D4, from K11
          have s3_18_7_1 : d k = c k + (LeanBridges.Functions.sgn a : ℂ) * g k := by simp (disch := omega) only [hD4]
          -- 3.18.7.2. calculation
          calc c k * t ^ k.toNat + (LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat) = (c k + (LeanBridges.Functions.sgn a : ℂ) * g k) * t ^ k.toNat := by ring1
            _ = d k * t ^ k.toNat := congrArg (fun u : ℂ => u * t ^ k.toNat) s3_18_7_1.symm
        -- 3.18.8. proof
        -- what this block shows, Lean's types give
        -- 3.18.9. calculation
        calc (∑ᶠ τ ∈ (Y ∪ ({a} : Set (↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ))), ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = (∑ᶠ τ ∈ Y, ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) + (LeanBridges.Functions.sgn a : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add_one_complex (t := (fun τ : ↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ => (LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)))) (X := LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := Y) (a := a) hK s3_6 s3_5.1 s3_5.2)
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + (LeanBridges.Functions.sgn a : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x) : ℂ)) := congrArg (fun u : ℂ => u + (LeanBridges.Functions.sgn a : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf a x) : ℂ))) s3_18_1
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + (LeanBridges.Functions.sgn a : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (t * p x - q x : ℂ)) := congrArg (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + (LeanBridges.Functions.sgn a : ℂ) * u) s3_18_5
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + (LeanBridges.Functions.sgn a : ℂ) * (∑ k ∈ Finset.Icc (0 : ℤ) m, (g k * t ^ k.toNat : ℂ)) := congrArg (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + (LeanBridges.Functions.sgn a : ℂ) * u) s3_18_2
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat) : ℂ)) := congrArg (fun u : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) + u) s3_18_6
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat + (LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat) : ℂ)) := by
              have hI : (∑ d ∈ Finset.Icc (0 : ℤ) m, (c d * t ^ d.toNat + (LeanBridges.Functions.sgn a : ℂ) * (g d * t ^ d.toNat) : ℂ)) = (∑ d ∈ Finset.Icc (0 : ℤ) m, (c d * t ^ d.toNat : ℂ)) + (∑ d ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Functions.sgn a : ℂ) * (g d * t ^ d.toNat) : ℂ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_add_complex (t := (fun k : ℤ => c k * t ^ k.toNat)) (u := (fun k : ℤ => (LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat))) (a := (0 : ℤ)) (b := m)))
              exact hI.symm
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (d k * t ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => c k * t ^ k.toNat + (LeanBridges.Functions.sgn a : ℂ) * (g k * t ^ k.toNat))) (u := (fun k : ℤ => d k * t ^ k.toNat)) (a := (0 : ℤ)) (b := m) s3_18_7)
      -- 3.19. exhibit, from 3.17, 3.18
      exact ⟨d, Set.mapsTo_univ _ _, s3_18⟩
  -- 4. instantiate Y := the permutations of {1, …, m} in line 3
  have r261_1 : LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ) ⊆ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)))
  have s4 : ∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∑ᶠ τ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)), ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ))) := by exact (s3 (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) r261_1)
  -- 5. obtain c from line 4
  obtain ⟨c, _, s5⟩ := s4
  -- 6. proof
  have s6 : ∀ t : ℂ, Matrix.det (t • P - Q) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) := by
    intro t
    -- 6.1. calculation
    calc Matrix.det (t • P - Q) = (∑ᶠ τ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)), ((LeanBridges.Functions.sgn τ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (t • P - Q) x (LeanBridges.Functions.valueOf τ x) : ℂ)) : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.def_determinant (n := m) hH1 (A := t • P - Q))
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)) := by exact (s5 t)
  -- 7. exhibit, from 5, 6
  exact ⟨c, Set.mapsTo_univ _ _, s6⟩

end Parley.Stdlib.Matrices.DeterminantOfALinearMatrix
