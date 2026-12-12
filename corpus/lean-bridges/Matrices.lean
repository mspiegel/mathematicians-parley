module

public import Lean.Parser.Command
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Finprod
public import Functions

/-!
# Matrices

A matrix is a Mathlib `Matrix` whose rows and columns are the page's own
numbers, `Finset.Icc 1 n` and `Finset.Icc 1 m`, and a vector a function on
`Finset.Icc 1 n`. Mathlib's matrix takes each index with a proof that it is
in range; the page writes A(i, j) with i and j alone. `entry A i j` is that
entry, and 0 off the matrix, as `x / 0` is 0: that i and j are in range is
the entry's condition, which the checker asks wherever an entry is written.
The same holds of a vector's `vectorEntry` and of `withColumn`, a column
replaced. `minor A i j` is A with row i and column j removed, renumbered
from 1, as set.mm's subMat1 renumbers it.
-/

public section

namespace LeanBridges.Matrices

variable {R : Type*}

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

/-- The entry of `b` numbered `i`; 0 off the vector. -/
def vectorEntry [Zero R] {n : ℤ} (b : ↥(Finset.Icc 1 n) → R) (i : ℤ) : R :=
  if h : i ∈ Finset.Icc 1 n then b ⟨i, h⟩ else 0

/-- `A` with its column `j` replaced by `b`; `A` itself for a `j` off the
matrix. -/
def withColumn {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) (j : ℤ)
    (b : ↥(Finset.Icc 1 n) → R) : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R :=
  if h : j ∈ Finset.Icc 1 m then A.updateCol ⟨j, h⟩ b else A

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
    (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) :
    Matrix.det (withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x)
      = vectorEntry x i := by
  unfold withColumn vectorEntry
  rw [dite_eq_left h2, dite_eq_left h2, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

/-- `thm:stdlib/matrices/product-with-a-column-of-the-identity-replaced`:
column i of A times the identity with column i replaced by x is A·x, which
is b (`Matrix.mul_updateCol`). -/
theorem product_with_a_column_of_the_identity_replaced (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)
    (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (b : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ)
    (h2 : i ∈ Finset.Icc (1 : ℤ) n) (h3 : Matrix.mulVec A x = b) :
    A * withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x
      = withColumn A i b := by
  unfold withColumn
  rw [dite_eq_left h2, dite_eq_left h2, Matrix.mul_updateCol, Matrix.mul_one, h3]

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
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)))
    (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hY : Set.MapsTo Y (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)))
    (h4 : ∀ k : ℤ, k ∈ Finset.Icc a b → X k = Y k) :
    (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, Y k) :=
  Finset.sum_congr rfl h4

/-- `mun:stdlib/matrices/matrix-sum-add`: the sum of sums is the sum of the
terms' sums (`Finset.sum_add_distrib`). -/
theorem matrix_sum_add (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)))
    (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hY : Set.MapsTo Y (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    (∑ k ∈ Finset.Icc a b, (X k + Y k))
      = (∑ k ∈ Finset.Icc a b, X k) + (∑ k ∈ Finset.Icc a b, Y k) :=
  Finset.sum_add_distrib

/-- `mun:stdlib/matrices/matrix-sum-left-product`: a matrix times a sum is
the sum of the products (`Finset.mul_sum`). -/
theorem matrix_sum_left_product (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    M * (∑ k ∈ Finset.Icc a b, X k) = (∑ k ∈ Finset.Icc a b, M * X k) :=
  Finset.mul_sum _ _ _

/-- `mun:stdlib/matrices/matrix-sum-telescopes`: the differences of
neighbours sum to the first less the last, by induction on the number of
terms. -/
theorem matrix_sum_telescopes (n : ℤ) (_h1 : 0 < n) (a b : ℤ) (h4 : b + 1 ≥ a)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc a (b + 1) : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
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
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) :
    (∑ k ∈ Finset.Icc (0 : ℤ) d, X k)
      = (∑ k ∈ Finset.Icc (0 : ℤ) (d - 1), X k) + X d := by
  simpa using sum_Icc_top X 0 (d - 1) (by omega)

/-- `mun:stdlib/matrices/matrix-sum-of-multiples`: numbers times one matrix,
summed, are their sum times it (`Finset.sum_smul`). -/
theorem matrix_sum_of_multiples (c : ℤ → ℂ) (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (M : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    (∑ k ∈ Finset.Icc a b, c k • M) = (∑ k ∈ Finset.Icc a b, (c k : ℂ)) • M :=
  Finset.sum_smul.symm

/-- `mun:stdlib/matrices/matrix-power-step`: A to the power m + 1 is A to
the power m times A (`pow_succ`), the exponent an integer at least 0. -/
theorem matrix_power_step (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (m : ℤ) (h2 : 0 ≤ m) :
    A ^ (m + 1).toNat = A ^ m.toNat * A := by
  rw [Int.toNat_add h2 zero_le_one, Int.toNat_one, pow_succ]

/-- A sum over the integers 0 to N − 1 is one over the naturals below N. -/
theorem sum_Icc_zero_toNat {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℤ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), f k) = ∑ m ∈ Finset.range N.toNat, f m := by
  refine Finset.sum_nbij' (fun k => k.toNat) (fun m => (m : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro m _; simp
  · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Int.toNat_of_nonneg hk.1]

open Polynomial in
/-- The determinant of a matrix of polynomials of degree at most 1, one
row of which is of constants, has degree at most one less than its size:
each product of its entries takes one from that row. -/
theorem natDegree_det_le_of_row {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*}
    [CommRing S] (M : Matrix ι ι S[X]) (j : ι) (h1 : ∀ a b, (M a b).natDegree ≤ 1)
    (h0 : ∀ b, (M j b).natDegree = 0) : M.det.natDegree ≤ Fintype.card ι - 1 := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have hc : σ.symm j ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hc, Equiv.apply_symm_apply, h0, zero_add,
    ← Finset.card_univ, ← Finset.card_erase_of_mem hc]
  refine (Finset.sum_le_sum fun i _ => h1 (σ i) i).trans ?_
  simp

open Polynomial in
/-- Each entry of the adjugate of the characteristic matrix is a polynomial
of degree less than the size: a cofactor, the determinant of the
characteristic matrix with a row replaced by constants
(`Matrix.adjugate_apply`). -/
theorem natDegree_adjugate_charmatrix_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ((Matrix.charmatrix A).adjugate i j).natDegree < Fintype.card ι := by
  rw [Matrix.adjugate_apply]
  have hpos := Fintype.card_pos (α := ι)
  refine lt_of_le_of_lt (natDegree_det_le_of_row _ j ?_ ?_) (by omega)
  · intro a b
    rcases eq_or_ne a j with rfl | ha
    · rw [Matrix.updateRow_self]
      rcases eq_or_ne b i with rfl | hb <;> simp [*]
    · rw [Matrix.updateRow_ne ha, Matrix.charmatrix_apply]
      rcases eq_or_ne a b with rfl | hab
      · simp only [Matrix.diagonal_apply_eq]
        exact (natDegree_sub_le _ _).trans (by simp)
      · simp [Matrix.diagonal_apply_ne _ hab]
  · intro b
    rw [Matrix.updateRow_self]
    rcases eq_or_ne b i with rfl | hb <;> simp [*]

open Polynomial in
/-- The characteristic matrix of A at t is t·I − A. -/
theorem charmatrix_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℂ) :
    (evalRingHom t).mapMatrix (Matrix.charmatrix A) = t • (1 : Matrix ι ι ℂ) - A := by
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

open Polynomial in
/-- `thm:stdlib/matrices/adjugate-of-a-characteristic-matrix`: adj(t·I − A)
is the adjugate of the characteristic matrix at t (`RingHom.map_adjugate`),
each entry a polynomial of degree less than n, and B(k) is the matrix of
their coefficients of t^k. -/
theorem adjugate_of_a_characteristic_matrix (n : ℤ) (h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    ∃ B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ,
      Set.MapsTo B (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)
        (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧
      (∀ t : ℂ, Matrix.adjugate
          (t • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) - A)
        = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), t ^ k.toNat • B k)) := by
  have : Nonempty (Finset.Icc (1 : ℤ) n) := ⟨⟨1, by simp; omega⟩⟩
  refine ⟨fun k => Matrix.of fun i j => ((Matrix.charmatrix A).adjugate i j).coeff k.toNat,
    fun _ _ => Set.mem_univ _, fun t => ?_⟩
  have hcard : Fintype.card (Finset.Icc (1 : ℤ) n) = n.toNat := by simp
  rw [← charmatrix_eval, ← RingHom.map_adjugate]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, coe_evalRingHom]
  rw [sum_Icc_zero_toNat
    (fun k => t ^ k.toNat * ((Matrix.charmatrix A).adjugate i j).coeff k.toNat)]
  simp only [Int.toNat_natCast]
  rw [eval_eq_sum_range' (n := n.toNat) (hcard ▸ natDegree_adjugate_charmatrix_lt A i j)]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

open Polynomial in
/-- `thm:stdlib/matrices/coefficients-of-equal-matrix-polynomials`: entry
(i, j) of each side is a polynomial in t, the two equal at every t, so equal
(`Polynomial.funext`), and X(k)(i, j) and Y(k)(i, j) are their coefficients
of t^k. -/
theorem coefficients_of_equal_matrix_polynomials (n : ℤ) (_h1 : 0 < n) (d : ℤ)
    (_h2 : 0 ≤ d) (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc (0 : ℤ) d : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)))
    (Y : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hY : Set.MapsTo Y (Set.Icc (0 : ℤ) d : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)))
    (h3 : ∀ t : ℂ, (∑ a ∈ Finset.Icc (0 : ℤ) d, t ^ a.toNat • X a)
      = (∑ a ∈ Finset.Icc (0 : ℤ) d, t ^ a.toNat • Y a))
    (k : ℤ) (h4 : k ∈ Finset.Icc (0 : ℤ) d) : X k = Y k := by
  rw [Finset.mem_Icc] at h4
  ext i j
  -- The entry's polynomial, its coefficient of t^m the entry of Z(m).
  let P : (ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) → ℂ[X] := fun Z =>
    ∑ m ∈ Finset.range (d + 1).toNat, C (Z m i j) * Polynomial.X ^ m
  have hP : ∀ Z : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, ∀ t : ℂ,
      (P Z).eval t = (∑ a ∈ Finset.Icc (0 : ℤ) d, t ^ a.toNat • Z a) i j := by
    intro Z t
    have e := sum_Icc_zero_toNat (fun a => (t ^ a.toNat • Z a) i j) (d + 1)
    rw [add_sub_cancel_right] at e
    rw [Matrix.sum_apply, e]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.toNat_natCast, mul_comm]
  have hc : ∀ Z : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ,
      (P Z).coeff k.toNat = Z k i j := by
    intro Z
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k.toNat]
    · simp [Int.toNat_of_nonneg h4.1]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exfalso; apply hk; simp; omega
  have hPQ : P X = P Y := Polynomial.funext fun t => by rw [hP, hP, h3]
  rw [← hc X, ← hc Y, hPQ]

/-- The normalizer of an `algebra` step between matrices: products
distributed over sums and differences, numbers moved out of products,
products associated, the identity and the zero matrix dropped and a
numeral power written out, all by Mathlib's laws of the matrix product,
which hold at every size; then `module` settles the sum of products that
is left, its numbers as coefficients. -/
macro "matrix_expand" : tactic =>
  `(tactic| (simp -failIfUnchanged only [Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, pow_zero, pow_succ]; module))

/-- `mun:stdlib/matrices/matrix-entry-of-a-combination`: entry (i, j) of
c·X − Y, the operations taken entry by entry. -/
theorem matrix_entry_of_a_combination (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m) (c : ℂ)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    entry (c • X - Y) i j = c * entry X i j - entry Y i j := by
  simp [entry, h4, h5]

/-- `mun:stdlib/matrices/matrix-entry-of-a-sum`: entry (i, j) of X + c·Y,
the operations taken entry by entry. -/
theorem matrix_entry_of_a_sum (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m) (c : ℂ)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) m) :
    entry (X + c • Y) i j = entry X i j + c * entry Y i j := by
  simp [entry, h4, h5]

/-- `mun:stdlib/matrices/minor-of-a-combination`: the minor of c·X − Y,
entry by entry. -/
theorem minor_of_a_combination (n : ℤ) (_h1 : 0 < n) (c : ℂ)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (i : ℤ) (_h3 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (_h4 : j ∈ Finset.Icc (1 : ℤ) n) :
    minor (c • X - Y) i j = c • minor X i j - minor Y i j := by
  ext x y
  simp [minor]

/-- `mun:stdlib/matrices/matrix-entry-of-a-sum-of-multiples`: an entry of a
sum of multiples of matrices (`Matrix.sum_apply`). -/
theorem matrix_entry_of_a_sum_of_multiples (c : ℤ → ℂ) (n : ℤ) (_h1 : 0 < n) (a b : ℤ)
    (X : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (_hX : Set.MapsTo X (Set.Icc a b : Set ℤ)
      (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)))
    (i : ℤ) (h4 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h5 : j ∈ Finset.Icc (1 : ℤ) n) :
    entry (∑ k ∈ Finset.Icc a b, c k • X k) i j
      = (∑ k ∈ Finset.Icc a b, (c k * entry (X k) i j : ℂ)) := by
  simp [entry, h4, h5, Matrix.sum_apply]

/-- `mun:stdlib/matrices/matrices-equal-by-entries`: matrices with the same
entries are equal (`Matrix.ext`). -/
theorem matrices_equal_by_entries (n : ℤ) (_h1 : 0 < n) (m : ℤ) (_h2 : 0 < m)
    (X : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (Y : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ)
    (h3 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 m →
      entry X i j = entry Y i j)) :
    X = Y := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simpa [entry, hi, hj] using h3 i hi j hj

/-- `def:stdlib/matrices/determinant`: the determinant as a sum over the
permutations of {1, …, n} as the page has them, maps on the set itself.
Each is an `Equiv.Perm` of that set, one for one; `Matrix.det_apply`, of
the transpose reindexed to the set, is the same sum over those. -/
theorem determinant (n : ℤ) (_h1 : 0 ≤ n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    Matrix.det A = (∑ᶠ σ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) n : Set ℤ)),
      ((LeanBridges.Functions.sgn σ : ℂ) * (∏ x ∈ Finset.Icc (1 : ℤ) n,
        (entry A x (LeanBridges.Functions.valueOf σ x) : ℂ)) : ℂ)) := by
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
  have hsgn : (LeanBridges.Functions.sgn (φ e) : ℂ) = ((Equiv.Perm.sign e : ℤˣ) : ℤ) := by
    unfold LeanBridges.Functions.sgn
    rw [dite_eq_left hfin]
    have hchoose : hfin.2.choose = e := by
      ext x
      exact (hfin.2.choose_spec x).symm
    rw [hchoose]
    congr <;> exact Subsingleton.elim _ _
  have hprod : (∏ x ∈ Finset.Icc (1 : ℤ) n,
      (entry A x (LeanBridges.Functions.valueOf (φ e) x) : ℂ))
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

/-- `def:stdlib/matrices/adjugate`: entry (i, j) of the adjugate is the
cofactor of entry (j, i). Renumbered from 0 the matrix is one over `Fin`,
where `Matrix.adjugate_fin_succ_eq_det_submatrix` gives that cofactor with
`Fin.succAbove`, which skips a row as `skipping` does. -/
theorem adjugate (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)
    (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) (j : ℤ) (h3 : j ∈ Finset.Icc (1 : ℤ) n) :
    entry (Matrix.adjugate A) i j = (-1) ^ (i + j).toNat * Matrix.det (minor A j i) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, n = (M : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  let E := finIcc (M + 1) n (by push_cast; omega)
  let E' := finIcc M (n - 1) (by omega)
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := Matrix.reindex E.symm E.symm A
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
  rw [hsum, pow_add (-1 : ℂ) ((q : ℕ) + (p : ℕ)) 2, neg_one_sq, mul_one]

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

end LeanBridges.Matrices
