module

public import Lean.Parser.Command
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Finprod
public import Functions

/-!
# Matrices

A matrix is a Mathlib `Matrix` whose rows and columns are the page's own
numbers, `Finset.Icc 1 n` and `Finset.Icc 1 m`, and a vector an n × 1
matrix, its one column `Finset.Icc 1 1`, as the page reads it. Mathlib's
matrix takes each index with a proof that it is in range; the page writes
A(i, j) with i and j alone. `entry A i j` is that entry, and 0 off the
matrix, as `x / 0` is 0: that i and j are in range is the entry's
condition, which the checker asks wherever an entry is written. x(i) of a
vector is `entry x i 1`, and a 1 × 1 matrix is the number `entry M 1 1`.
The same holds of `withColumn`, a column replaced. `minor A i j` is A with
row i and column j removed, renumbered from 1, as set.mm's subMat1
renumbers it.
-/

public section

namespace LeanBridges.Matrices

variable {R : Type*}

-- The field a record's entries are in: one bridge serves the record over
-- ℝ and its copy over ℂ.
variable {K : Type*} [Field K]

/-- The entry of `A` in row `i` and column `j`; 0 off the matrix. -/
def entry [Zero R] {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R)
    (i j : ℤ) : R :=
  if h : i ∈ Finset.Icc 1 n ∧ j ∈ Finset.Icc 1 m then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The matrix whose entry in row `i` and column `j` is `f i j`, as a define
writes a matrix entry by entry, `let E(x, y) = …, for x ∈ {1, …, n},
y ∈ {1, …, m}`. -/
def ofEntries {n m : ℤ} (f : ℤ → ℤ → R) : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R :=
  fun i j => f i j

/-- Entry (i, j) of the matrix `f` writes is `f i j`, for `i` and `j` in
range. -/
@[simp] theorem entry_ofEntries [Zero R] {n m : ℤ} (f : ℤ → ℤ → R) {i j : ℤ}
    (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 m) :
    entry (ofEntries (n := n) (m := m) f) i j = f i j := by
  simp [entry, ofEntries, hi, hj]

/-- A real matrix as a complex one, each entry cast: Lean adds and
multiplies matrices only of one type, so a real matrix the page uses
beside complex ones is taken into theirs. -/
def complexOf {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℝ) :
    Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℂ :=
  A.map (fun x => (x : ℂ))

/-- An entry of a real matrix taken as complex is its real entry, cast. -/
@[simp] theorem entry_complexOf {n m : ℤ}
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℝ) (i j : ℤ) :
    entry (complexOf A) i j = ((entry A i j : ℝ) : ℂ) := by
  unfold entry complexOf
  split_ifs <;> simp

/-! `complexOf` is a cast, as `(x : ℂ)` of a real number is: a law a real
matrix cites over ℂ is taken back to ℝ by `exact_mod_cast`, which moves it
through sums, multiples, products, traces and determinants by these. -/

attribute [coe] complexOf

@[norm_cast] theorem complexOf_add {n m : ℤ}
    (A B : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℝ) :
    complexOf (A + B) = complexOf A + complexOf B := by
  ext i j
  simp [complexOf]

@[norm_cast] theorem complexOf_sub {n m : ℤ}
    (A B : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℝ) :
    complexOf (A - B) = complexOf A - complexOf B := by
  ext i j
  simp [complexOf]

/-- A real multiple, as `norm_cast` writes `(c : ℂ) • M` first. -/
@[norm_cast] theorem complexOf_smul {n m : ℤ} (c : ℝ)
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℝ) :
    complexOf (c • A) = c • complexOf A := by
  ext i j
  simp [complexOf]

@[norm_cast] theorem complexOf_mul {n m k : ℤ}
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) ℝ)
    (B : Matrix (Finset.Icc 1 m) (Finset.Icc 1 k) ℝ) :
    complexOf (A * B) = complexOf A * complexOf B := by
  ext i j
  simp only [complexOf, Matrix.map_apply, Matrix.mul_apply]
  exact map_sum Complex.ofRealHom _ _ |>.trans (by simp)

@[norm_cast] theorem trace_complexOf {n : ℤ}
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 n) ℝ) :
    (complexOf A).trace = ((A.trace : ℝ) : ℂ) := by
  simp only [complexOf, Matrix.trace, Matrix.diag, Matrix.map_apply]
  exact (map_sum Complex.ofRealHom _ _).symm

@[norm_cast] theorem det_complexOf {n : ℤ}
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 n) ℝ) :
    (complexOf A).det = ((A.det : ℝ) : ℂ) := by
  unfold complexOf
  exact (RingHom.map_det Complex.ofRealHom A).symm

/-- `A` at sizes `n'` and `m'` equal to its own `n` and `m`: Lean types a
matrix by its sizes, so two sizes the page takes as one, (n + 1) − 1 and n,
equal by algebra, are two types until `A` is moved to the other's. The new
sizes are the type's to say, as where it stands or by an ascription. -/
def resized {n m n' m' : ℤ} (hn : n = n') (hm : m = m')
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) :
    Matrix (Finset.Icc 1 n') (Finset.Icc 1 m') R := by
  subst hn
  subst hm
  exact A

/-! `resized` goes inside sums, multiples and products, so that `algebra`
between matrices (`matrix_expand`) meets one atom wherever a matrix is moved
to the same sizes. -/

theorem resized_add [Add R] {n m n' m' : ℤ} (hn : n = n') (hm : m = m')
    (A B : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) :
    resized hn hm (A + B) = resized hn hm A + resized hn hm B := by
  subst hn
  subst hm
  rfl

theorem resized_sub [Sub R] {n m n' m' : ℤ} (hn : n = n') (hm : m = m')
    (A B : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) :
    resized hn hm (A - B) = resized hn hm A - resized hn hm B := by
  subst hn
  subst hm
  rfl

theorem resized_smul {S : Type*} [SMul S R] {n m n' m' : ℤ} (hn : n = n') (hm : m = m')
    (c : S) (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) :
    resized hn hm (c • A) = c • resized hn hm A := by
  subst hn
  subst hm
  rfl

theorem resized_mul [NonUnitalNonAssocSemiring R] {n m k n' k' : ℤ} (hn : n = n')
    (hk : k = k') (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R)
    (B : Matrix (Finset.Icc 1 m) (Finset.Icc 1 k) R) :
    resized hn hk (A * B) = resized hn (rfl : m = m) A * resized (rfl : m = m) hk B := by
  subst hn
  subst hk
  rfl

/-- A matrix moved to its own sizes is itself. -/
theorem resized_self {n m : ℤ} (hn : n = n) (hm : m = m)
    (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) :
    resized hn hm A = A := by
  rfl

/-- The one column of a vector, an n × 1 matrix. -/
def column1 : ↥(Finset.Icc (1 : ℤ) 1) :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩

/-- A vector has one column, and a 1 × 1 matrix one entry. -/
instance : Subsingleton ↥(Finset.Icc (1 : ℤ) 1) :=
  ⟨fun a b => Subtype.ext (by
    have ha := Finset.mem_Icc.mp a.2
    have hb := Finset.mem_Icc.mp b.2
    omega)⟩

/-- `A` with its column `j` replaced by the vector `b`, the one column of an
n × 1 matrix; `A` itself for a `j` off the matrix. -/
def withColumn {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) (j : ℤ)
    (b : Matrix (Finset.Icc 1 n) (Finset.Icc (1 : ℤ) 1) R) :
    Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R :=
  if h : j ∈ Finset.Icc 1 m then A.updateCol ⟨j, h⟩ (fun i => b i column1) else A

/-! The entries of a sum, a difference, a negation and a multiple are taken
entry by entry, at every i and j: off the matrix each side is 0. -/

theorem entry_add {n m : ℤ} (M N : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K) (i j : ℤ) :
    entry (M + N) i j = entry M i j + entry N i j := by
  unfold entry
  split_ifs <;> simp

theorem entry_sub {n m : ℤ} (M N : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K) (i j : ℤ) :
    entry (M - N) i j = entry M i j - entry N i j := by
  unfold entry
  split_ifs <;> simp

theorem entry_neg {n m : ℤ} (M : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K) (i j : ℤ) :
    entry (-M) i j = -entry M i j := by
  unfold entry
  split_ifs <;> simp

theorem entry_smul {n m : ℤ} (c : K) (M : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K)
    (i j : ℤ) : entry (c • M) i j = c * entry M i j := by
  unfold entry
  split_ifs <;> simp

theorem entry_zero {n m : ℤ} (i j : ℤ) :
    entry (0 : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K) i j = 0 := by
  unfold entry
  split_ifs <;> simp

/-- A 1 × 1 matrix is its own transpose: its one row is its one column. -/
theorem transpose_one_by_one
    (M : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) R) :
    Matrix.transpose M = M := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim i j
  rfl

/-- The number a 1 × 1 matrix is, of its transpose: xᵀ·y and yᵀ·x are one
number. -/
theorem entry_transpose_one [Zero R]
    (M : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) R) :
    entry (Matrix.transpose M) 1 1 = entry M 1 1 := by
  rw [transpose_one_by_one]

/-- A matrix of one column times a 1 × 1 matrix is the number in it times
the matrix: x·(yᵀ·z) = (yᵀ·z)·x. -/
theorem mul_one_by_one {n : ℤ} (M : Matrix (Finset.Icc 1 n) (Finset.Icc (1 : ℤ) 1) K)
    (N : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) K) :
    M * N = entry N 1 1 • M := by
  have he : entry N 1 1 = N column1 column1 := by
    unfold entry
    exact dif_pos ⟨column1.2, column1.2⟩
  ext i j
  obtain rfl : j = column1 := Subsingleton.elim j column1
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ column1, Matrix.smul_apply, smul_eq_mul, he]
  exact mul_comm _ _

/-- A 1 × 1 matrix times a matrix of one row is the number in it times the
matrix: (xᵀ·y)·zᵀ, a product of matrices, is the number xᵀ·y times the row
zᵀ. -/
theorem one_by_one_mul {m : ℤ} (N : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) K)
    (M : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc 1 m) K) :
    N * M = entry N 1 1 • M := by
  have he : entry N 1 1 = N column1 column1 := by
    unfold entry
    exact dif_pos ⟨column1.2, column1.2⟩
  ext i j
  obtain rfl : i = column1 := Subsingleton.elim i column1
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ column1, Matrix.smul_apply, smul_eq_mul, he]

/-- The number a product of 1 × 1 matrices is, the product of theirs. -/
theorem entry_mul_one (M N : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) K) :
    entry (M * N) 1 1 = entry M 1 1 * entry N 1 1 := by
  rw [mul_one_by_one, entry_smul]
  exact mul_comm (entry N 1 1) (entry M 1 1)

/-- The number the 1 × 1 identity is, 1. -/
theorem entry_one_by_one_one :
    entry (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) K) 1 1 = 1 := by
  have he : entry (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) K) 1 1 =
      (1 : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) K) column1 column1 := by
    unfold entry
    exact dif_pos ⟨column1.2, column1.2⟩
  rw [he, Matrix.one_apply_eq]

/-- Two 1 × 1 matrices whose numbers are equal are equal: each has one
entry. -/
theorem one_by_one_ext [Zero R]
    {M N : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc (1 : ℤ) 1) R}
    (h : entry M 1 1 = entry N 1 1) : M = N := by
  have hM : entry M 1 1 = M column1 column1 := by
    unfold entry
    exact dif_pos ⟨column1.2, column1.2⟩
  have hN : entry N 1 1 = N column1 column1 := by
    unfold entry
    exact dif_pos ⟨column1.2, column1.2⟩
  ext i j
  obtain rfl : i = column1 := Subsingleton.elim i column1
  obtain rfl : j = column1 := Subsingleton.elim j column1
  rw [← hM, ← hN]
  exact h

/-- The row or column of the whole matrix that `x` of a minor stands for,
when `i` is the one removed: `x` below it and `x + 1` from it on. -/
def skipping (i x : ℤ) : ℤ := if x < i then x else x + 1

theorem skipping_mem {n i x : ℤ} (h : x ∈ Finset.Icc (1 : ℤ) (n - 1)) :
    skipping i x ∈ Finset.Icc (1 : ℤ) n := by
  unfold skipping
  simp only [Finset.mem_Icc] at h ⊢
  split_ifs <;> omega

/-- `A` with row `i` and column `j` removed, renumbered from 1: entry
(x, y) of the minor is entry (`skipping i x`, `skipping j y`) of `A`. -/
def minor {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) (i j : ℤ) :
    Matrix (Finset.Icc (1 : ℤ) (n - 1)) (Finset.Icc (1 : ℤ) (m - 1)) R :=
  fun x y => A ⟨skipping i x, skipping_mem x.2⟩ ⟨skipping j y, skipping_mem y.2⟩

/-- `thm:stdlib/matrices/determinant-of-the-identity-with-a-column-replaced`:
the Cramer map of the identity is the identity (`Matrix.cramer_one`), and
its value at i is this determinant (`Matrix.cramer_apply`). -/
theorem determinant_of_the_identity_with_a_column_replaced (n : ℤ) (_h1 : 0 < n)
    (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (i : ℤ)
    (h2 : i ∈ Finset.Icc (1 : ℤ) n) :
    Matrix.det (withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x)
      = entry x i 1 := by
  have hx : i ∈ Finset.Icc (1 : ℤ) n ∧ (1 : ℤ) ∈ Finset.Icc (1 : ℤ) 1 := ⟨h2, column1.2⟩
  unfold withColumn entry
  rw [dite_eq_left h2, dite_eq_left hx, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

/-- `thm:stdlib/matrices/product-with-a-column-of-the-identity-replaced`:
column i of A times the identity with column i replaced by x is A·x, which
is b (`Matrix.mul_updateCol`): the one column of A·x is A times x's one
column. -/
theorem product_with_a_column_of_the_identity_replaced (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)
    (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ)
    (b : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (i : ℤ)
    (h2 : i ∈ Finset.Icc (1 : ℤ) n) (h3 : A * x = b) :
    A * withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x
      = withColumn A i b := by
  have hv : Matrix.mulVec A (fun k => x k column1) = fun k => b k column1 := by
    subst h3
    rfl
  unfold withColumn
  rw [dite_eq_left h2, dite_eq_left h2, Matrix.mul_updateCol, Matrix.mul_one, hv]

/-- The sum over a to c + 1 is the sum over a to c and the last term, of a
range of integers that is empty or not. -/
theorem sum_Icc_top {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a c : ℤ) (h : a ≤ c + 1) :
    (∑ k ∈ Finset.Icc a (c + 1), f k) = (∑ k ∈ Finset.Icc a c, f k) + f (c + 1) := by
  have hs : Finset.Icc a (c + 1) = insert (c + 1) (Finset.Icc a c) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- `mun:stdlib/matrices/matrix-sum-termwise`: sums of matrices equal term
by term are equal (`Finset.sum_congr`). -/
theorem matrix_sum_termwise (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)))
    (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hY : Set.MapsTo Y (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)))
    (h4 : ∀ k : ℤ, k ∈ Finset.Icc a b → X k = Y k) :
    (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, Y k) :=
  Finset.sum_congr rfl h4

/-- `mun:stdlib/matrices/matrix-sum-add`: the sum of sums is the sum of the
terms' sums (`Finset.sum_add_distrib`). -/
theorem matrix_sum_add (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)))
    (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hY : Set.MapsTo Y (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K))) :
    (∑ k ∈ Finset.Icc a b, (X k + Y k))
      = (∑ k ∈ Finset.Icc a b, X k) + (∑ k ∈ Finset.Icc a b, Y k) :=
  Finset.sum_add_distrib

/-- `mun:stdlib/matrices/matrix-sum-left-product`: a matrix times a sum is
the sum of the products (`Finset.mul_sum`). -/
theorem matrix_sum_left_product (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K))) :
    M * (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, M * X k) :=
  Finset.mul_sum _ _ _

/-- `mun:stdlib/matrices/matrix-sum-telescopes`: the differences of
neighbours sum to the first less the last, by induction on the number of
terms. -/
theorem matrix_sum_telescopes (n : ℤ) (_h1 : 0 < n) (a b : ℤ) (h4 : b + 1 ≥ a)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hX : Set.MapsTo X (Set.Icc a (b + 1) : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K))) :
    (∑ k ∈ Finset.Icc a b, (X k - X (k + 1))) = X a - X (b + 1) := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b + 1 - a)
  obtain rfl : b = a + j - 1 := by omega
  clear hj h4 _hX
  induction j with
  | zero => simp
  | succ j ih =>
    have e : a + ((j + 1 : ℕ) : ℤ) - 1 = (a + (j : ℤ) - 1) + 1 := by push_cast; ring
    rw [e, sum_Icc_top _ a _ (by omega), ih]
    abel

/-- `mun:stdlib/matrices/matrix-sum-last`: the last term taken off a sum
from 0 (`sum_Icc_top`). -/
theorem matrix_sum_last (n : ℤ) (_h1 : 0 < n) (d : ℤ) (h2 : 0 < d)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hX : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K))) :
    (∑ k ∈ Finset.Icc (0 : ℤ) d, X k)
      = (∑ k ∈ Finset.Icc (0 : ℤ) (d - 1), X k) + X d := by
  simpa using sum_Icc_top X 0 (d - 1) (by omega)

/-- `mun:stdlib/matrices/matrix-sum-of-multiples`: numbers times one matrix,
summed, are their sum times it (`Finset.sum_smul`). -/
theorem matrix_sum_of_multiples (c : ℤ → K) (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K) :
    (∑ k ∈ Finset.Icc a b, c k • M) = (∑ k ∈ Finset.Icc a b, (c k : K)) • M :=
  Finset.sum_smul.symm

/-- `mun:stdlib/matrices/matrix-power-step`: A to the power m + 1 is A to
the power m times A (`pow_succ`), the exponent an integer at least 0. -/
theorem matrix_power_step (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K) (m : ℤ) (h2 : 0 ≤ m) :
    A ^ (m + 1).toNat = A ^ m.toNat * A := by
  rw [Int.toNat_add h2 zero_le_one, Int.toNat_one, pow_succ]

/-- A row times a product of a column and a row is the number the row times
the column is, times the second row: xᵀ·(y·zᵀ) = (xᵀ·y)·zᵀ, as a product
written grouped on the right meets it. -/
theorem one_by_one_mul_assoc {n m : ℤ}
    (M : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc 1 n) K)
    (N : Matrix (Finset.Icc 1 n) (Finset.Icc (1 : ℤ) 1) K)
    (P : Matrix (Finset.Icc (1 : ℤ) 1) (Finset.Icc 1 m) K) :
    M * (N * P) = entry (M * N) 1 1 • P := by
  rw [← Matrix.mul_assoc, one_by_one_mul]

/-- The normal form of an `algebra` step between matrices, vectors among
them, or between numbers some of which are 1 × 1 matrices: transposes
pushed to the letters, products distributed over sums, differences and
negations, numbers moved out of products, products associated to the
right, the identity and the zero matrix dropped and a numeral power
written out, all by Mathlib's laws of the matrix product, which hold at
every size; an entry `entry M 1 1` taken through sums, differences,
negations and multiples, and the 1 × 1 identity's taken as 1. A 1 × 1 factor of a vector or a row is taken out
as the number it is (`mul_one_by_one`, `one_by_one_mul`) at a product
before the products inside it are associated, which would part its
factors: (xᵀ·y)·zᵀ is (xᵀ·y) times zᵀ before it is xᵀ·(y·zᵀ). What is left
is a sum of products of letters with numbers as coefficients, or an
equation of numbers whose atoms are each the entry of a product of
letters. -/
macro "matrix_normal" : tactic =>
  `(tactic| simp -failIfUnchanged only [Matrix.transpose_mul, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    ↓mul_one_by_one, ↓one_by_one_mul, one_by_one_mul_assoc, Matrix.mul_assoc,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    pow_zero, pow_succ, entry_add, entry_sub, entry_neg, entry_smul,
    entry_zero, entry_one_by_one_one, resized_add, resized_sub, resized_smul,
    resized_mul, resized_self])

/-- The normalizer of an `algebra` step between matrices: `matrix_normal`,
then `module` settles the sum of products that is left, its numbers as
coefficients. -/
macro "matrix_expand" : tactic => `(tactic| (matrix_normal; module))

/-- The normalizer of an `algebra` step between numbers some of which are
1 × 1 matrices, xᵀ·A·y or the dot product x·y: `matrix_normal`, then
`ring1` settles the equation of numbers. -/
macro "one_by_one_expand" : tactic => `(tactic| (matrix_normal; ring1))

/-- `module` of a step that divides by a number: the scalars of each
product of letters matched as `module` matches them, and each equation of
scalars settled by `field`, from the facts in scope that each number the
step divides by is not 0. -/
macro "module_field" : tactic => `(tactic| (match_scalars <;> field))

/-- `mun:stdlib/matrices/matrix-entry-of-a-combination`: entry (i, j) of
c·X − Y, the operations taken entry by entry. -/
theorem matrix_entry_of_a_combination (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m) (c : K)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    entry (c • X - Y) i j = c * entry X i j - entry Y i j := by
  simp [entry, h4, h5]

/-- `mun:stdlib/matrices/matrix-entry-of-a-sum`: entry (i, j) of X + c·Y,
the operations taken entry by entry. -/
theorem matrix_entry_of_a_sum (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m) (c : K)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    entry (X + c • Y) i j = entry X i j + c * entry Y i j := by
  simp [entry, h4, h5]

/-- `mun:stdlib/matrices/minor-of-a-combination`: the minor of c·X − Y,
entry by entry. -/
theorem minor_of_a_combination (n : ℤ) (_h1 : 0 < n) (c : K)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (i : ℤ) (_h3 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (_h4 : j ∈ Finset.Icc (1 : ℤ) n)
    (_h5 : n ≥ 2) :
    minor (c • X - Y) i j = c • minor X i j - minor Y i j := by
  ext x y
  simp [minor]

/-- `mun:stdlib/matrices/matrix-entry-of-a-sum-of-multiples`: an entry of a
sum of multiples of matrices (`Matrix.sum_apply`). -/
theorem matrix_entry_of_a_sum_of_multiples (c : ℤ → K) (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)))
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) n) :
    entry (∑ k ∈ Finset.Icc a b, c k • X k) i j
      = (∑ k ∈ Finset.Icc a b, (c k * entry (X k) i j : K)) := by
  simp [entry, h4, h5, Matrix.sum_apply]

/-- `mun:stdlib/matrices/matrices-equal-by-entries`: matrices with the same
entries are equal (`Matrix.ext`). -/
theorem matrices_equal_by_entries (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (h3 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 m →
      entry X i j = entry Y i j)) :
    X = Y := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simpa [entry, hi, hj] using h3 i hi j hj

/-- `mun:stdlib/matrices/matrix-with-real-entries`: a complex matrix whose
entries are all real is a real matrix raised into ℂ, the one of its entries'
real parts. -/
theorem matrix_with_real_entries (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (h3 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 m →
      (∃ r : ℝ, (r : ℂ) = entry X i j))) :
    ∃ R : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ, complexOf R = X := by
  refine ⟨fun i j => (X i j).re, ?_⟩
  ext ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨r, hr⟩ := h3 i hi j hj
  have hx : X ⟨i, hi⟩ ⟨j, hj⟩ = (r : ℂ) := by
    rw [hr]
    simp [entry, hi, hj]
  change (((X ⟨i, hi⟩ ⟨j, hj⟩).re : ℝ) : ℂ) = X ⟨i, hi⟩ ⟨j, hj⟩
  rw [hx, Complex.ofReal_re]

/-- `def:stdlib/matrices/determinant`: the determinant as a sum over the
permutations of {1, …, n} as the page has them, maps on the set itself.
Each is an `Equiv.Perm` of that set, one for one; `Matrix.det_apply`, of
the transpose reindexed to the set, is the same sum over those. -/
theorem determinant (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K) :
    Matrix.det A = (∑ᶠ σ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)),
      ((LeanBridges.Functions.sgn σ : K) * (∏ x ∈ Finset.Icc (1 : ℤ) n,
        (entry A x (LeanBridges.Functions.valueOf σ x) : K)) : K)) := by
  classical
  set X : Set ℤ := Set.Icc (1 : ℤ) n with hX
  let φ : Equiv.Perm ↥X → (↥X → ℤ) := fun e x => (e x : ℤ)
  have hφ : Function.Injective φ := by
    intro e f h
    ext x
    exact congrFun h x
  have himage : LeanBridges.Functions.permutations X = φ '' Set.univ := by
    ext g
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, trivial, funext fun x => (he x).symm⟩
    · rintro ⟨e, -, rfl⟩
      exact ⟨e, fun x => rfl⟩
  rw [himage, finsum_mem_image hφ.injOn, finsum_mem_univ, finsum_eq_sum_of_fintype]
  let τ : ↥(Finset.Icc (1 : ℤ) n) ≃ ↥X :=
    Equiv.subtypeEquivRight (fun x => by simp [hX])
  rw [← Matrix.det_transpose, ← Matrix.det_reindex_self τ, Matrix.det_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hfin : X.Finite ∧ ∃ f : Equiv.Perm ↥X, ∀ x, φ e x = f x :=
    ⟨Set.finite_Icc _ _, e, fun _ => rfl⟩
  have hsgn : (LeanBridges.Functions.sgn (φ e) : K) = ((Equiv.Perm.sign e : ℤˣ) : ℤ) := by
    unfold LeanBridges.Functions.sgn
    rw [dite_eq_left hfin]
    have hchoose : hfin.2.choose = e := by
      ext x
      exact (hfin.2.choose_spec x).symm
    rw [hchoose]
    congr <;> exact Subsingleton.elim _ _
  have hprod : (∏ x ∈ Finset.Icc (1 : ℤ) n,
      (entry A x (LeanBridges.Functions.valueOf (φ e) x) : K))
      = ∏ i : ↥X, (Matrix.reindex τ τ A.transpose) (e i) i := by
    rw [← Finset.prod_coe_sort]
    refine Fintype.prod_equiv τ _ _ fun x => ?_
    have hx : (x : ℤ) ∈ X := Finset.mem_Icc.mp x.2
    have hv : LeanBridges.Functions.valueOf (φ e) (x : ℤ) = (e ⟨x, hx⟩ : ℤ) := by
      simp [LeanBridges.Functions.valueOf, hx, φ]
    have hm : ((e ⟨x, hx⟩ : ℤ)) ∈ Finset.Icc (1 : ℤ) n :=
      Finset.mem_Icc.mpr (e ⟨x, hx⟩).2
    have hboth : (x : ℤ) ∈ Finset.Icc (1 : ℤ) n ∧ ((e ⟨x, hx⟩ : ℤ)) ∈ Finset.Icc (1 : ℤ) n :=
      ⟨x.2, hm⟩
    simp only [entry, hv, hboth, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.transpose_apply]
    rfl
  rw [hsgn, hprod, Units.smul_def]
  simp [zsmul_eq_mul]

/-- The integers 1 to c, for a c that is the natural number N, numbered
from 0 as `Fin N` numbers them. -/
def finIcc (N : ℕ) (c : ℤ) (hc : c = N) : Fin N ≃ ↥(Finset.Icc (1 : ℤ) c) where
  toFun k := ⟨(k : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by have := k.2; omega⟩⟩
  invFun x := ⟨(x.1 - 1).toNat, by have := Finset.mem_Icc.mp x.2; omega⟩
  left_inv k := by
    ext
    simp
  right_inv x := by
    ext
    have := Finset.mem_Icc.mp x.2
    simp
    omega

/-- `def:stdlib/matrices/adjugate`, its sentence 1: the adjugate of a 1 × 1
matrix is the identity, its rows being one. -/
theorem adjugate_1 (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K) :
    n = 1 → Matrix.adjugate A = 1 := by
  intro h
  subst h
  exact Matrix.adjugate_eq_one_of_card_eq_one (by simp)

/-- `def:stdlib/matrices/adjugate`, its sentence 2: entry (i, j) of the
adjugate is the cofactor of entry (j, i). Renumbered from 0 the matrix is
one over `Fin`, where `Matrix.adjugate_fin_succ_eq_det_submatrix` gives that
cofactor with `Fin.succAbove`, which skips a row as `skipping` does. -/
theorem adjugate (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K)
    (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h3 : j ∈ Finset.Icc (1 : ℤ) n) :
    2 ≤ n → entry (Matrix.adjugate A) i j = (-1) ^ (i + j).toNat * Matrix.det (minor A j i) := by
  intro _h
  obtain ⟨M, hM⟩ : ∃ M : ℕ, n = (M : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  let E := finIcc (M + 1) n (by push_cast; omega)
  let E' := finIcc M (n - 1) (by omega)
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) K := Matrix.reindex E.symm E.symm A
  have hA : A = Matrix.reindex E E B := by
    ext x y
    simp [B]
  have hadj : Matrix.adjugate A = Matrix.reindex E E (Matrix.adjugate B) := by
    rw [← Matrix.adjugate_reindex, ← hA]
  have hi := Finset.mem_Icc.mp h2
  have hj := Finset.mem_Icc.mp h3
  let p := E.symm ⟨i, h2⟩
  let q := E.symm ⟨j, h3⟩
  have hpv : (p : ℕ) = (i - 1).toNat := rfl
  have hqv : (q : ℕ) = (j - 1).toNat := rfl
  have hminor : Matrix.reindex E'.symm E'.symm (minor A j i)
      = B.submatrix q.succAbove p.succAbove := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, minor, B, Equiv.symm_symm]
    congr 1 <;> ext <;>
      simp only [E, E', finIcc, Equiv.coe_fn_mk, skipping, Fin.succAbove,
        Fin.lt_def, hpv, hqv] <;>
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> push_cast <;> omega
  have hdet : Matrix.det (minor A j i) = Matrix.det (B.submatrix q.succAbove p.succAbove) := by
    rw [← hminor, Matrix.det_reindex_self]
  have hboth : i ∈ Finset.Icc (1 : ℤ) n ∧ j ∈ Finset.Icc (1 : ℤ) n := ⟨h2, h3⟩
  unfold entry
  rw [dite_eq_left hboth, hadj]
  change Matrix.adjugate B p q = _
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix B p q, ← hdet]
  have hsum : (i + j).toNat = (q : ℕ) + (p : ℕ) + 2 := by
    rw [hpv, hqv]
    omega
  rw [hsum, pow_add (-1 : K) ((q : ℕ) + (p : ℕ)) 2, neg_one_sq, mul_one]

/-- `mun:stdlib/matrices/permutations-finite`: each permutation of
{1, …, n} as the page has it is an `Equiv.Perm` of that finite set. -/
theorem permutations_finite (n : ℤ) (_h1 : 0 ≤ n) :
    (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)).Finite := by
  classical
  have : Fintype ↥(Set.Icc (1 : ℤ) n) := (Set.finite_Icc (1 : ℤ) n).fintype
  refine (Set.finite_range (fun e : Equiv.Perm ↥(Set.Icc (1 : ℤ) n) =>
    fun x => ((e x : ↥(Set.Icc (1 : ℤ) n)) : ℤ))).subset ?_
  rintro g ⟨e, he⟩
  exact ⟨e, funext fun x => (he x).symm⟩

/-- `mun:stdlib/matrices/permutation-value`: a permutation of {1, …, n}
takes each of its members to one of them. -/
theorem permutation_value (n : ℤ) (_h1 : 0 ≤ n)
    (σ : ↥((Set.Icc (1 : ℤ) n : Set ℤ)) → ℤ)
    (h2 : σ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ))
    (x : ℤ) (h3 : x ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Functions.valueOf σ x ∈ Finset.Icc (1 : ℤ) n := by
  obtain ⟨e, he⟩ := h2
  have hx : x ∈ (Set.Icc (1 : ℤ) n : Set ℤ) := by simpa using h3
  have hv : LeanBridges.Functions.valueOf σ x = (e ⟨x, hx⟩ : ℤ) := by
    simp [LeanBridges.Functions.valueOf, hx, he]
  rw [hv]
  exact Finset.mem_Icc.mpr (e ⟨x, hx⟩).2

/-- `def:stdlib/matrices/transpose`: entry (i, j) of the transpose is entry
(j, i) of the matrix (`Matrix.transpose_apply`). -/
theorem transpose (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) m) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) n) :
    entry (Matrix.transpose A) i j = entry A j i := by
  simp [entry, h4, h5]

/-- `def:stdlib/matrices/trace`: the trace, Mathlib's sum of the diagonal
over the rows as a type, is the sum of the diagonal entries over the
numbers 1 to n (`Finset.sum_coe_sort`). -/
theorem trace (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) K) :
    Matrix.trace A = ∑ i ∈ Finset.Icc (1 : ℤ) n, entry A i i := by
  rw [← Finset.sum_coe_sort (Finset.Icc (1 : ℤ) n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [entry, Matrix.diag, x.2]

/-- `mun:stdlib/matrices/matrix-entry-of-a-product`: entry (i, j) of a
product is row i against column j (`Matrix.mul_apply`), summed over the
numbers 1 to m. -/
theorem matrix_entry_of_a_product (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m)
    (p : ℤ) (_h3 : 0 < p)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K)
    (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) p) K)
    (i : ℤ) (h6 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h7 : j ∈ Finset.Icc (1 : ℤ) p) :
    entry (A * B) i j = ∑ k ∈ Finset.Icc (1 : ℤ) m, entry A i k * entry B k j := by
  rw [eq_comm, ← Finset.sum_coe_sort (Finset.Icc (1 : ℤ) m)]
  simp only [entry, h6, h7, and_self, dite_true, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.2]

/-- `mun:stdlib/matrices/sum-of-entries-swapped`: the entries summed by
rows and then columns, or the other way (`Finset.sum_comm`). -/
theorem sum_of_entries_swapped (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) K) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n, ∑ j ∈ Finset.Icc (1 : ℤ) m, entry A i j
      = ∑ j ∈ Finset.Icc (1 : ℤ) m, ∑ i ∈ Finset.Icc (1 : ℤ) n, entry A i j :=
  Finset.sum_comm

end LeanBridges.Matrices
