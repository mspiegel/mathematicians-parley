module

public import Functions
public import Matrices
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset

/-! Written from corpus/stdlib/matrices.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Matrices

theorem thm_determinant_of_a_product (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.det (A * B) = Matrix.det A * Matrix.det B :=
  Matrix.det_mul A B

theorem thm_determinant_of_the_identity_with_a_column_replaced (n : ℤ) (h1 : 0 < n) (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) :
    Matrix.det (LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x) = LeanBridges.Matrices.vectorEntry x i :=
  LeanBridges.Matrices.determinant_of_the_identity_with_a_column_replaced n h1 x i h2

theorem thm_product_with_a_column_of_the_identity_replaced (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (b : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) (h3 : Matrix.mulVec A x = b) :
    A * LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x = LeanBridges.Matrices.withColumn A i b :=
  LeanBridges.Matrices.product_with_a_column_of_the_identity_replaced n h1 A x b i h2 h3

theorem thm_product_with_the_adjugate (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    A * Matrix.adjugate A = Matrix.det A • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :=
  Matrix.mul_adjugate A

theorem thm_product_with_the_adjugate_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    A * Matrix.adjugate A = Matrix.det A • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :=
  Matrix.mul_adjugate A

theorem def_determinant (n : ℤ) (h1 : 0 ≤ n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.det A = (∑ᶠ σ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)), ((LeanBridges.Functions.sgn σ : ℝ) * (∏ x ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A x (LeanBridges.Functions.valueOf σ x) : ℝ)) : ℝ)) :=
  LeanBridges.Matrices.determinant n h1 A

theorem def_determinant_complex (n : ℤ) (h1 : 0 ≤ n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    Matrix.det A = (∑ᶠ σ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)), ((LeanBridges.Functions.sgn σ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A x (LeanBridges.Functions.valueOf σ x) : ℂ)) : ℂ)) :=
  LeanBridges.Matrices.determinant n h1 A

theorem mun_permutations_finite (n : ℤ) (h1 : 0 ≤ n) :
    (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)).Finite :=
  LeanBridges.Matrices.permutations_finite n h1

theorem mun_permutation_value (n : ℤ) (h1 : 0 ≤ n) (σ : ↥((Set.Icc (1 : ℤ) n : Set ℤ)) → ℤ) (h2 : σ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)) (x : ℤ) (h3 : x ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Functions.valueOf σ x ∈ Finset.Icc (1 : ℤ) n :=
  LeanBridges.Matrices.permutation_value n h1 σ h2 x h3

theorem mun_sign (n : ℤ) (h1 : 0 ≤ n) (σ : ↥((Set.Icc (1 : ℤ) n : Set ℤ)) → ℤ) (h2 : σ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)) :
    True :=
  trivial

theorem mun_sign_complex (n : ℤ) (h1 : 0 ≤ n) (σ : ↥((Set.Icc (1 : ℤ) n : Set ℤ)) → ℤ) (h2 : σ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)) :
    True :=
  trivial

theorem def_adjugate (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h3 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (Matrix.adjugate A) i j = (-1) ^ (i + j).toNat * Matrix.det (LeanBridges.Matrices.minor A j i) :=
  LeanBridges.Matrices.adjugate n h1 A i h2 j h3

theorem def_adjugate_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h3 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (Matrix.adjugate A) i j = (-1) ^ (i + j).toNat * Matrix.det (LeanBridges.Matrices.minor A j i) :=
  LeanBridges.Matrices.adjugate n h1 A i h2 j h3

theorem mun_matrix_entry_of_a_combination (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (c : ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    LeanBridges.Matrices.entry (c • X - Y) i j = c * LeanBridges.Matrices.entry X i j - LeanBridges.Matrices.entry Y i j :=
  LeanBridges.Matrices.matrix_entry_of_a_combination n h1 m h2 c X Y i h4 j h5

theorem mun_matrix_entry_of_a_combination_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (c : ℂ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    LeanBridges.Matrices.entry (c • X - Y) i j = c * LeanBridges.Matrices.entry X i j - LeanBridges.Matrices.entry Y i j :=
  LeanBridges.Matrices.matrix_entry_of_a_combination n h1 m h2 c X Y i h4 j h5

theorem mun_matrix_entry_of_a_sum (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (c : ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    LeanBridges.Matrices.entry (X + c • Y) i j = LeanBridges.Matrices.entry X i j + c * LeanBridges.Matrices.entry Y i j :=
  LeanBridges.Matrices.matrix_entry_of_a_sum n h1 m h2 c X Y i h4 j h5

theorem mun_matrix_entry_of_a_sum_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (c : ℂ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    LeanBridges.Matrices.entry (X + c • Y) i j = LeanBridges.Matrices.entry X i j + c * LeanBridges.Matrices.entry Y i j :=
  LeanBridges.Matrices.matrix_entry_of_a_sum n h1 m h2 c X Y i h4 j h5

theorem mun_minor_of_a_combination (n : ℤ) (h1 : 0 < n) (c : ℝ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (i : ℤ) (h3 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h4 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.minor (c • X - Y) i j = c • LeanBridges.Matrices.minor X i j - LeanBridges.Matrices.minor Y i j :=
  LeanBridges.Matrices.minor_of_a_combination n h1 c X Y i h3 j h4

theorem mun_minor_of_a_combination_complex (n : ℤ) (h1 : 0 < n) (c : ℂ) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (i : ℤ) (h3 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h4 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.minor (c • X - Y) i j = c • LeanBridges.Matrices.minor X i j - LeanBridges.Matrices.minor Y i j :=
  LeanBridges.Matrices.minor_of_a_combination n h1 c X Y i h3 j h4

theorem mun_matrix_entry_of_a_sum_of_multiples (c : ℤ → ℝ) (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (∑ k ∈ Finset.Icc a b, c k • X k) i j = (∑ k ∈ Finset.Icc a b, (c k * LeanBridges.Matrices.entry (X k) i j : ℝ)) :=
  LeanBridges.Matrices.matrix_entry_of_a_sum_of_multiples c n h1 a b X hX i h4 j h5

theorem mun_matrix_entry_of_a_sum_of_multiples_complex (c : ℤ → ℂ) (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (∑ k ∈ Finset.Icc a b, c k • X k) i j = (∑ k ∈ Finset.Icc a b, (c k * LeanBridges.Matrices.entry (X k) i j : ℂ)) :=
  LeanBridges.Matrices.matrix_entry_of_a_sum_of_multiples c n h1 a b X hX i h4 j h5

theorem mun_matrices_equal_by_entries (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (h3 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 m → LeanBridges.Matrices.entry X i j = LeanBridges.Matrices.entry Y i j)) :
    X = Y :=
  LeanBridges.Matrices.matrices_equal_by_entries n h1 m h2 X Y h3

theorem mun_matrices_equal_by_entries_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (h3 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 m → LeanBridges.Matrices.entry X i j = LeanBridges.Matrices.entry Y i j)) :
    X = Y :=
  LeanBridges.Matrices.matrices_equal_by_entries n h1 m h2 X Y h3

theorem mun_matrix_sum_termwise (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hY : Set.MapsTo Y (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (h4 : ∀ k : ℤ, k ∈ Finset.Icc a b → X k = Y k) :
    (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, Y k) :=
  LeanBridges.Matrices.matrix_sum_termwise n h1 a b X hX Y hY h4

theorem mun_matrix_sum_termwise_complex (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hY : Set.MapsTo Y (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (h4 : ∀ k : ℤ, k ∈ Finset.Icc a b → X k = Y k) :
    (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, Y k) :=
  LeanBridges.Matrices.matrix_sum_termwise n h1 a b X hX Y hY h4

theorem mun_matrix_sum_add (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hY : Set.MapsTo Y (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) :
    (∑ k ∈ Finset.Icc a b, (X k + Y k)) = (∑ k ∈ Finset.Icc a b, X k) + (∑ k ∈ Finset.Icc a b, Y k) :=
  LeanBridges.Matrices.matrix_sum_add n h1 a b X hX Y hY

theorem mun_matrix_sum_add_complex (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hY : Set.MapsTo Y (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    (∑ k ∈ Finset.Icc a b, (X k + Y k)) = (∑ k ∈ Finset.Icc a b, X k) + (∑ k ∈ Finset.Icc a b, Y k) :=
  LeanBridges.Matrices.matrix_sum_add n h1 a b X hX Y hY

theorem mun_matrix_sum_left_product (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) :
    M * (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, M * X k) :=
  LeanBridges.Matrices.matrix_sum_left_product n h1 a b M X hX

theorem mun_matrix_sum_left_product_complex (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hX : Set.MapsTo X (Set.Icc a b : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    M * (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, M * X k) :=
  LeanBridges.Matrices.matrix_sum_left_product n h1 a b M X hX

theorem mun_matrix_sum_telescopes (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (h4 : b + 1 ≥ a) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hX : Set.MapsTo X (Set.Icc a (b + 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) :
    (∑ k ∈ Finset.Icc a b, (X k - X (k + 1))) = X a - X (b + 1) :=
  LeanBridges.Matrices.matrix_sum_telescopes n h1 a b h4 X hX

theorem mun_matrix_sum_telescopes_complex (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (h4 : b + 1 ≥ a) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hX : Set.MapsTo X (Set.Icc a (b + 1) : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    (∑ k ∈ Finset.Icc a b, (X k - X (k + 1))) = X a - X (b + 1) :=
  LeanBridges.Matrices.matrix_sum_telescopes n h1 a b h4 X hX

theorem mun_matrix_sum_last (n : ℤ) (h1 : 0 < n) (d : ℤ) (h2 : 0 < d) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (hX : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ))) :
    (∑ k ∈ Finset.Icc (0 : ℤ) d, X k) = (∑ k ∈ Finset.Icc (0 : ℤ) (d - 1), X k) + X d :=
  LeanBridges.Matrices.matrix_sum_last n h1 d h2 X hX

theorem mun_matrix_sum_last_complex (n : ℤ) (h1 : 0 < n) (d : ℤ) (h2 : 0 < d) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hX : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    (∑ k ∈ Finset.Icc (0 : ℤ) d, X k) = (∑ k ∈ Finset.Icc (0 : ℤ) (d - 1), X k) + X d :=
  LeanBridges.Matrices.matrix_sum_last n h1 d h2 X hX

theorem mun_matrix_sum_of_multiples (c : ℤ → ℝ) (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    (∑ k ∈ Finset.Icc a b, c k • M) = (∑ k ∈ Finset.Icc a b, (c k : ℝ)) • M :=
  LeanBridges.Matrices.matrix_sum_of_multiples c n h1 a b M

theorem mun_matrix_sum_of_multiples_complex (c : ℤ → ℂ) (n : ℤ) (h1 : 0 < n) (a : ℤ) (b : ℤ) (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    (∑ k ∈ Finset.Icc a b, c k • M) = (∑ k ∈ Finset.Icc a b, (c k : ℂ)) • M :=
  LeanBridges.Matrices.matrix_sum_of_multiples c n h1 a b M

theorem mun_matrix_power_step (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (m : ℤ) (h2 : 0 ≤ m) :
    A ^ (m + 1).toNat = A ^ m.toNat * A :=
  LeanBridges.Matrices.matrix_power_step n h1 A m h2

theorem mun_matrix_power_step_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (m : ℤ) (h2 : 0 ≤ m) :
    A ^ (m + 1).toNat = A ^ m.toNat * A :=
  LeanBridges.Matrices.matrix_power_step n h1 A m h2

theorem def_transpose (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (i : ℤ) (h3 : i ∈ Finset.Icc (1 : ℤ) m) (j : ℤ) (h4 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (Matrix.transpose A) i j = LeanBridges.Matrices.entry A j i :=
  LeanBridges.Matrices.transpose n h1 m h2 A i h3 j h4

theorem def_transpose_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (i : ℤ) (h3 : i ∈ Finset.Icc (1 : ℤ) m) (j : ℤ) (h4 : j ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.entry (Matrix.transpose A) i j = LeanBridges.Matrices.entry A j i :=
  LeanBridges.Matrices.transpose n h1 m h2 A i h3 j h4

theorem thm_transpose_of_a_product (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (p : ℤ) (h3 : 0 < p) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) p) ℝ) :
    Matrix.transpose (A * B) = Matrix.transpose B * Matrix.transpose A :=
  Matrix.transpose_mul A B

theorem thm_transpose_of_a_product_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (p : ℤ) (h3 : 0 < p) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) p) ℂ) :
    Matrix.transpose (A * B) = Matrix.transpose B * Matrix.transpose A :=
  Matrix.transpose_mul A B

theorem thm_transpose_twice (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) :
    Matrix.transpose (Matrix.transpose A) = A :=
  Matrix.transpose_transpose A

theorem thm_transpose_twice_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) :
    Matrix.transpose (Matrix.transpose A) = A :=
  Matrix.transpose_transpose A

theorem thm_determinant_of_a_transpose (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.det (Matrix.transpose A) = Matrix.det A :=
  Matrix.det_transpose A

theorem thm_determinant_of_a_transpose_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    Matrix.det (Matrix.transpose A) = Matrix.det A :=
  Matrix.det_transpose A

theorem def_inverse (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (h2 : Matrix.det A ≠ 0) :
    A⁻¹ = (1 / Matrix.det A) • Matrix.adjugate A :=
  by rw [Matrix.inv_def, Ring.inverse_eq_inv', one_div]

theorem def_inverse_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (h2 : Matrix.det A ≠ 0) :
    A⁻¹ = (1 / Matrix.det A) • Matrix.adjugate A :=
  by rw [Matrix.inv_def, Ring.inverse_eq_inv', one_div]

theorem thm_product_with_the_inverse (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (h2 : Matrix.det A ≠ 0) :
    A * A⁻¹ = (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :=
  Matrix.mul_nonsing_inv A h2.isUnit

theorem thm_product_with_the_inverse_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (h2 : Matrix.det A ≠ 0) :
    A * A⁻¹ = (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :=
  Matrix.mul_nonsing_inv A h2.isUnit

theorem thm_inverse_times_the_matrix (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (h2 : Matrix.det A ≠ 0) :
    A⁻¹ * A = (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :=
  Matrix.nonsing_inv_mul A h2.isUnit

theorem thm_inverse_times_the_matrix_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (h2 : Matrix.det A ≠ 0) :
    A⁻¹ * A = (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :=
  Matrix.nonsing_inv_mul A h2.isUnit

theorem def_trace (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.trace A = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℝ)) :=
  LeanBridges.Matrices.trace n h1 A

theorem def_trace_complex (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    Matrix.trace A = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℂ)) :=
  LeanBridges.Matrices.trace n h1 A

theorem mun_matrix_entry_of_a_product (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (p : ℤ) (h3 : 0 < p) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) p) ℝ) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) p) :
    LeanBridges.Matrices.entry (A * B) i j = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k j : ℝ)) :=
  LeanBridges.Matrices.matrix_entry_of_a_product n h1 m h2 p h3 A B i h4 j h5

theorem mun_matrix_entry_of_a_product_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (p : ℤ) (h3 : 0 < p) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) p) ℂ) (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) p) :
    LeanBridges.Matrices.entry (A * B) i j = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k j : ℂ)) :=
  LeanBridges.Matrices.matrix_entry_of_a_product n h1 m h2 p h3 A B i h4 j h5

theorem mun_sum_of_entries_swapped (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) n, (∑ j ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i j : ℝ) : ℝ)) = (∑ j ∈ Finset.Icc (1 : ℤ) m, (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i j : ℝ) : ℝ)) :=
  LeanBridges.Matrices.sum_of_entries_swapped n h1 m h2 A

theorem mun_sum_of_entries_swapped_complex (n : ℤ) (h1 : 0 < n) (m : ℤ) (h2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) n, (∑ j ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i j : ℂ) : ℂ)) = (∑ j ∈ Finset.Icc (1 : ℤ) m, (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i j : ℂ) : ℂ)) :=
  LeanBridges.Matrices.sum_of_entries_swapped n h1 m h2 A

end Parley.Items.Stdlib.Matrices
