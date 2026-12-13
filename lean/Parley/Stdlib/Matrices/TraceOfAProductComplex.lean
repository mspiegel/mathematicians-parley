module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Matrices
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.TraceOfAProductComplex

theorem trace_of_a_product_complex (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) n) ℂ) :
    Matrix.trace (A * B) = Matrix.trace (B * A) := by
  set C : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℂ := LeanBridges.Matrices.ofEntries (fun i : ℤ => fun k : ℤ => LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k i) with hD1
  -- 1. proof
  have s1 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → LeanBridges.Matrices.entry (A * B) i i = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry C i k : ℂ)) := by
    intro i hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. proof
    have s1_1 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k i = LeanBridges.Matrices.entry C i k := by
      intro k hK2
      have hK2_bounds := Finset.mem_Icc.mp hK2
      -- 1.1.1. D1, from K1, K2
      simp (disch := omega) only [hD1, LeanBridges.Matrices.entry_ofEntries _ hK1 hK2]
    -- 1.2. calculation
    calc LeanBridges.Matrices.entry (A * B) i i = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k i : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_product_complex (n := n) hH1 (m := m) hH2 (p := n) hH1 (A := A) (B := B) (i := i) hK1 (j := i) hK1)
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry C i k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k i)) (u := (fun k : ℤ => LeanBridges.Matrices.entry C i k)) (a := (1 : ℤ)) (b := m) s1_1)
  -- 2. proof
  have s2 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → LeanBridges.Matrices.entry (B * A) k k = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry C i k : ℂ)) := by
    intro k hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 2.1. proof
    have s2_1 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → LeanBridges.Matrices.entry B k i * LeanBridges.Matrices.entry A i k = LeanBridges.Matrices.entry C i k := by
      intro i hK4
      have hK4_bounds := Finset.mem_Icc.mp hK4
      -- 2.1.1. D1, from K3, K4
      have s2_1_1 : LeanBridges.Matrices.entry C i k = LeanBridges.Matrices.entry A i k * LeanBridges.Matrices.entry B k i := by simp (disch := omega) only [hD1, LeanBridges.Matrices.entry_ofEntries _ hK4 hK3]
      -- 2.1.2. algebra, from 2.1.1
      linear_combination (-1) * s2_1_1
    -- 2.2. calculation
    calc LeanBridges.Matrices.entry (B * A) k k = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry B k i * LeanBridges.Matrices.entry A i k : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_product_complex (n := m) hH2 (m := n) hH1 (p := m) hH2 (A := B) (B := A) (i := k) hK3 (j := k) hK3)
      _ = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry C i k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun i : ℤ => LeanBridges.Matrices.entry B k i * LeanBridges.Matrices.entry A i k)) (u := (fun i : ℤ => LeanBridges.Matrices.entry C i k)) (a := (1 : ℤ)) (b := n) s2_1)
  -- 3. def:trace-complex n := m, A := B·A
  have s3 : Matrix.trace (B * A) = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (B * A) k k : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.def_trace_complex (n := m) hH2 (A := B * A))
  -- 4. calculation
  calc Matrix.trace (A * B) = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry (A * B) i i : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.def_trace_complex (n := n) hH1 (A := A * B))
    _ = (∑ i ∈ Finset.Icc (1 : ℤ) n, (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry C i k : ℂ) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun i : ℤ => LeanBridges.Matrices.entry (A * B) i i)) (u := (fun i : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry C i k : ℂ))) (a := (1 : ℤ)) (b := n) s1)
    _ = (∑ k ∈ Finset.Icc (1 : ℤ) m, (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry C i k : ℂ) : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.mun_sum_of_entries_swapped_complex (n := n) hH1 (m := m) hH2 (A := C))
    _ = (∑ k ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry (B * A) k k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => ∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry C i k : ℂ))) (u := (fun k : ℤ => LeanBridges.Matrices.entry (B * A) k k)) (a := (1 : ℤ)) (b := m) (fun k h_k => (s2 k h_k).symm))
    _ = Matrix.trace (B * A) := congrArg (fun t : ℂ => t) s3.symm

end Parley.Stdlib.Matrices.TraceOfAProductComplex
