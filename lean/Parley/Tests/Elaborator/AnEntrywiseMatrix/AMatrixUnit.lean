module

public import Matrices
public import Mathlib.Algebra.Order.Module.Field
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
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/elaborator/an-entrywise-matrix.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEntrywiseMatrix.AMatrixUnit

theorem a_matrix_unit (n : ℤ) (hH1 : 0 < n) (d : ℤ) (hH2 : 0 ≤ d) (r : ℤ) (hH3 : r ∈ Finset.Icc (1 : ℤ) n) (s : ℤ) (hH4 : s ∈ Finset.Icc (1 : ℤ) n) (x : ℤ) (hH5 : x ∈ Finset.Icc (1 : ℤ) n) (y : ℤ) (hH6 : y ∈ Finset.Icc (1 : ℤ) n) (hH7 : x ≠ r) (B : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) (hH8 : Set.MapsTo B (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (w : ℤ → ℂ) :
    (∃ C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ, Set.MapsTo C (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 0 d → LeanBridges.Matrices.entry (C k) x y = LeanBridges.Matrices.entry (B k) x y)) := by
  set! E : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ := LeanBridges.Matrices.ofEntries (fun i : ℤ => fun j : ℤ => @ite _ (i = r ∧ j = s) (Classical.propDecidable (i = r ∧ j = s)) 1 0) with hD1
  set! C : ℤ → Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ := fun k : ℤ => B k + w k • LeanBridges.Matrices.complexOf E with hD2
  -- 1. membership, from D1
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. mun:function-into, from 2
  have s3 : Set.MapsTo C (Set.Icc (0 : ℤ) d : Set ℤ) (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := C) (X := (Set.Icc (0 : ℤ) d : Set ℤ)) (Y := (Set.univ : Set (Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ))) (by intro x _; exact Set.mem_univ _))
  -- 4. contradiction
  have s4 : ¬ (x = r ∧ y = s) := by
    intro hS
    -- 4.1. restate H7
    have s4_1 : x ≠ r := by exact hH7
    exact s4_1 hS.1
  -- 5. D1, from H5, H6, 4
  have s5 : LeanBridges.Matrices.entry E x y = 0 := by simp (disch := omega) only [hD1, LeanBridges.Matrices.entry_ofEntries _ hH5 hH6, ↓ite_eq_right s4]
  -- 6. proof
  have s6 : ∀ k : ℤ, k ∈ Finset.Icc 0 d → LeanBridges.Matrices.entry (C k) x y = LeanBridges.Matrices.entry (B k) x y := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 6.1. mun:function-value f := w, from K2
    -- 6.2. calculation
    have r62_1 : k ∈ Finset.Icc (0 : ℤ) d := by exact hK2
    calc LeanBridges.Matrices.entry (C k) x y = LeanBridges.Matrices.entry (B k + w k • LeanBridges.Matrices.complexOf E) x y := by simp (disch := omega) only [hD2]
      _ = LeanBridges.Matrices.entry (B k) x y + w k * ((LeanBridges.Matrices.entry E x y : ℝ) : ℂ) := by
          have hI : LeanBridges.Matrices.entry (B k + w k • LeanBridges.Matrices.complexOf E) x y = LeanBridges.Matrices.entry (B k) x y + w k * ((LeanBridges.Matrices.entry E x y : ℝ) : ℂ) := by (have hyp := ((Parley.Items.Stdlib.Matrices.mun_matrix_entry_of_a_sum (n := n) hH1 (m := n) hH1 (c := w k) (X := B k) (Y := LeanBridges.Matrices.complexOf E) (i := x) hH5 (j := y) hH6)); simp only [LeanBridges.Matrices.entry_complexOf] at hyp; exact hyp)
          exact hI
      _ = LeanBridges.Matrices.entry (B k) x y + w k * 0 := by
          have e_w : ((LeanBridges.Matrices.entry E x y : ℝ) : ℂ) = 0 := by have hyp := congrArg (fun x : ℝ => (x : ℂ)) s5; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℂ => LeanBridges.Matrices.entry (B k) x y + w k * t) e_w
      _ = LeanBridges.Matrices.entry (B k) x y := by ring1
  -- 7. exhibit, from 3, 6
  exact ⟨C, Set.mapsTo_univ _ _, s6⟩

end Parley.Tests.Elaborator.AnEntrywiseMatrix.AMatrixUnit
