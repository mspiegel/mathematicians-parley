module

public import Matrices
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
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
public import Parley.Stdlib.Matrices.TraceOfAProduct

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealTraceOfAProduct

theorem a_real_trace_of_a_product (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.trace (A * B) = Matrix.trace (B * A) := by
  -- 1. thm:trace-of-a-product
  have hI : Matrix.trace (A * B) = Matrix.trace (B * A) := by exact_mod_cast ((Parley.Stdlib.Matrices.TraceOfAProduct.trace_of_a_product (n := n) hH1 (m := m) hH2 (A := LeanBridges.Matrices.complexOf A) (B := LeanBridges.Matrices.complexOf B)))
  exact hI

end Parley.Tests.Stdlib.Matrices.ARealTraceOfAProduct
