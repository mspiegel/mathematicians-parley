module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/elaborator/identity-elements/matrix-rule-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.MatrixRuleCited.Control

theorem control (B : Set ℂ) (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (g : ℤ → ℂ) (hH4 : Set.MapsTo g (Set.univ : Set ℤ) B) (j : ℤ) (hH6 : ∃ m : ℤ, (m : ℂ) = g j + 0) (F : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hD1 : ∀ k : ℤ, F k = (k : ℂ) • A) :
    (∑ k ∈ Finset.Icc (0 : ℤ) n, (k : ℂ) • F (Classical.choose (show ∃ m : ℤ, (m : ℂ) = g j by simpa only [add_zero] using hH6) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (k : ℂ) • F (Classical.choose (show ∃ m : ℤ, (m : ℂ) = g j by simpa only [add_zero] using hH6) : ℤ)) + (n : ℂ) • F (Classical.choose (show ∃ m : ℤ, (m : ℂ) = g j by simpa only [add_zero] using hH6) : ℤ) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:matrix-sum-last d := n, from H6, H7, 1
  exact (Parley.Items.Stdlib.Matrices.mun_matrix_sum_last (n := n) hH1 (d := n) hH1 (X := (fun k : ℤ => (k : ℂ) • F (Classical.choose (show ∃ m : ℤ, (m : ℂ) = g j by simpa only [add_zero] using hH6) : ℤ))) (Set.mapsTo_univ _ _))

end Parley.Tests.Elaborator.IdentityElements.MatrixRuleCited.Control
