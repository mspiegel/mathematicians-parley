module

public import Matrices
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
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
public import Parley.Stdlib.Matrices.TraceOfACombination

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealTraceOfACombination

theorem a_real_trace_of_a_combination (n : ℤ) (hH1 : 0 < n) (c : ℝ) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.trace (c • A + B) = c * Matrix.trace A + Matrix.trace B := by
  -- 1. thm:trace-of-a-combination
  have hI : Matrix.trace (c • A + B) = c * Matrix.trace A + Matrix.trace B := by exact_mod_cast ((Parley.Stdlib.Matrices.TraceOfACombination.trace_of_a_combination (n := n) hH1 (c := (c : ℂ)) (A := LeanBridges.Matrices.complexOf A) (B := LeanBridges.Matrices.complexOf B)))
  exact hI

end Parley.Tests.Stdlib.Matrices.ARealTraceOfACombination
