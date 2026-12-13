module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Matrices
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Matrices.TraceOfACombinationComplex

theorem trace_of_a_combination_complex (n : ℤ) (hH1 : 0 < n) (c : ℂ) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    Matrix.trace (c • A + B) = c * Matrix.trace A + Matrix.trace B := by
  -- 1. algebra
  have s1 : c • A + B = B + c • A := by linear_combination (norm := matrix_expand)
  -- 2. proof
  have s2 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → LeanBridges.Matrices.entry (c • A + B) i i = LeanBridges.Matrices.entry B i i + c * LeanBridges.Matrices.entry A i i := by
    intro i hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 2.1. calculation
    calc LeanBridges.Matrices.entry (c • A + B) i i = LeanBridges.Matrices.entry (B + c • A) i i := congrArg (fun t : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ => LeanBridges.Matrices.entry t i i) s1
      _ = LeanBridges.Matrices.entry B i i + c * LeanBridges.Matrices.entry A i i := by exact (Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum_complex (n := n) hH1 (m := n) hH1 (c := c) (X := B) (Y := A) (i := i) hK1 (j := i) hK1)
  -- 3. mun:sum-scaled-complex a := 1, b := n
  have s3 : c * (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℂ)) = (∑ i ∈ Finset.Icc (1 : ℤ) n, (c * LeanBridges.Matrices.entry A i i : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := (fun i : ℤ => LeanBridges.Matrices.entry A i i)) (a := (1 : ℤ)) (b := n) (c := c))
  -- 4. def:trace-complex
  have s4 : Matrix.trace A = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.def_trace_complex (n := n) hH1 (A := A))
  -- 5. def:trace-complex A := B
  have s5 : Matrix.trace B = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry B i i : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.def_trace_complex (n := n) hH1 (A := B))
  -- 6. calculation
  calc Matrix.trace (c • A + B) = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry (c • A + B) i i : ℂ)) := by exact (Parley.Items.Stdlib.Matrices.def_trace_complex (n := n) hH1 (A := c • A + B))
    _ = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry B i i + c * LeanBridges.Matrices.entry A i i : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun i : ℤ => LeanBridges.Matrices.entry (c • A + B) i i)) (u := (fun i : ℤ => LeanBridges.Matrices.entry B i i + c * LeanBridges.Matrices.entry A i i)) (a := (1 : ℤ)) (b := n) s2)
    _ = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry B i i : ℂ)) + (∑ i ∈ Finset.Icc (1 : ℤ) n, (c * LeanBridges.Matrices.entry A i i : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add_complex (t := (fun i : ℤ => LeanBridges.Matrices.entry B i i)) (u := (fun i : ℤ => c * LeanBridges.Matrices.entry A i i)) (a := (1 : ℤ)) (b := n))
    _ = (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry B i i : ℂ)) + c * (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℂ)) := congrArg (fun t : ℂ => (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry B i i : ℂ)) + t) s3.symm
    _ = Matrix.trace B + c * (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℂ)) := congrArg (fun t : ℂ => t + c * (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i i : ℂ))) s5.symm
    _ = Matrix.trace B + c * Matrix.trace A := congrArg (fun t : ℂ => Matrix.trace B + c * t) s4.symm
    _ = c * Matrix.trace A + Matrix.trace B := by ring1

end Parley.Stdlib.Matrices.TraceOfACombinationComplex
