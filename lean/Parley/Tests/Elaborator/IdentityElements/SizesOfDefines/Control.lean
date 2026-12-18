module

public import Matrices
public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/sizes-of-defines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.SizesOfDefines.Control

theorem control (g : ℤ → ℤ) (hH1 : Set.MapsTo g {n : ℤ | 0 < n} {n : ℤ | 0 < n}) (E : Matrix (Finset.Icc (1 : ℤ) (g 1)) (Finset.Icc (1 : ℤ) (g 1)) ℂ) (hD1 : E = LeanBridges.Matrices.ofEntries (fun i : ℤ => fun j : ℤ => (i : ℂ) + (j : ℂ))) (F : Matrix (Finset.Icc (1 : ℤ) (g 1)) (Finset.Icc (1 : ℤ) (g 1)) ℂ) (hD2 : F = LeanBridges.Matrices.ofEntries (fun i : ℤ => fun j : ℤ => (i : ℂ) * (j : ℂ))) :
    E + F = F + E := by
  -- 1. algebra
  linear_combination (norm := matrix_expand)

end Parley.Tests.Elaborator.IdentityElements.SizesOfDefines.Control
