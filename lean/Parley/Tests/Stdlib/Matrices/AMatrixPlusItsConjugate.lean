module

public import Matrices
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices
public import Parley.Stdlib.Numbers.SumWithConjugateReal

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.AMatrixPlusItsConjugate

theorem a_matrix_plus_its_conjugate (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    (∃ m : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ, LeanBridges.Matrices.complexOf m = LeanBridges.Matrices.ofEntries (fun i : ℤ => fun j : ℤ => LeanBridges.Matrices.entry A i j + (starRingEnd ℂ) (LeanBridges.Matrices.entry A i j))) := by
  -- 1. proof
  have s1 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → (∀ j : ℤ, j ∈ Finset.Icc 1 n → (∃ m : ℝ, (m : ℂ) = LeanBridges.Matrices.entry A i j + (starRingEnd ℂ) (LeanBridges.Matrices.entry A i j))) := by
    intro i hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    intro j hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 1.1. D1, from K1, K2
    have s1_1 : LeanBridges.Matrices.entry A i j + (starRingEnd ℂ) (LeanBridges.Matrices.entry A i j) = LeanBridges.Matrices.entry A i j + (starRingEnd ℂ) (LeanBridges.Matrices.entry A i j) := rfl
    -- 1.2. mun:sum-with-conjugate-real z := A(i, j)
    have s1_2 : ∃ m : ℝ, (m : ℂ) = LeanBridges.Matrices.entry A i j + (starRingEnd ℂ) (LeanBridges.Matrices.entry A i j) := by exact (Parley.Stdlib.Numbers.SumWithConjugateReal.sum_with_conjugate_real (z := LeanBridges.Matrices.entry A i j))
    -- 1.3. substitute C(i, j) = A(i, j) + conj(A(i, j)) (line 1.1) into line 1.2
    exact s1_2
  -- 2. mun:matrix-with-real-entries, from 1
  exact (Parley.Items.Stdlib.Matrices.mun_matrix_with_real_entries (n := n) hH1 (m := n) hH1 (X := LeanBridges.Matrices.ofEntries (fun i : ℤ => fun j : ℤ => LeanBridges.Matrices.entry A i j + (starRingEnd ℂ) (LeanBridges.Matrices.entry A i j))) (by simpa +contextual only [LeanBridges.Matrices.entry_ofEntries] using s1))

end Parley.Tests.Stdlib.Matrices.AMatrixPlusItsConjugate
