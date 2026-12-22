module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.PuncturedIntervalReal

theorem punctured_interval_real (f : ℝ → ℝ) (a : ℝ) (δ : ℝ) :
    (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by
  -- 1. mun:difference-subset X := (a − δ, a + δ), Y := {a}
  have s1 : (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ (Set.Ioo (a - δ) (a + δ) : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Ioo (a - δ) (a + δ) : Set ℝ)) (Y := ({a} : Set ℝ)))
  -- 2. mun:open-interval-real a := a − δ, b := a + δ
  have s2 : (Set.Ioo (a - δ) (a + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a - δ) (b := a + δ))
  -- 3. mun:subset-transitive, from 1, 2
  have s3 : (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ)) (Y := (Set.Ioo (a - δ) (a + δ) : Set ℝ)) (Z := (Set.univ : Set ℝ)) s1 s2)
  -- 4. substitute
  have c1 : (Set.univ : Set ℝ) = (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.univ : Set ℝ)) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
  have row1 : (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact s3
  exact row1

end Parley.Stdlib.Limits.PuncturedIntervalReal
