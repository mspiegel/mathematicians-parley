module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/setmm/double-angle-cosine.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.DoubleAngleCosine.SineSquaredPlusCosineSquared

theorem sine_squared_plus_cosine_squared (A : ℂ) :
    Complex.sin A ^ 2 + Complex.cos A ^ 2 = 1 := by
  -- 1. mun:cos-negative a := A
  have s1 : Complex.cos (-A) = Complex.cos A := by exact (Parley.Items.Stdlib.Trigonometry.mun_cos_negative (a := A))
  -- 2. mun:sin-negative a := A
  have s2 : Complex.sin (-A) = -Complex.sin A := by exact (Parley.Items.Stdlib.Trigonometry.mun_sin_negative (a := A))
  -- 3. algebra
  have s3 : A + -A = 0 := by ring1
  -- 4. calculation
  calc Complex.sin A ^ 2 + Complex.cos A ^ 2 = Complex.cos A * Complex.cos A - Complex.sin A * -Complex.sin A := by ring1
    _ = Complex.cos A * Complex.cos A - Complex.sin A * Complex.sin (-A) := congrArg (fun t : ℂ => Complex.cos A * Complex.cos A - Complex.sin A * t) s2.symm
    _ = Complex.cos A * Complex.cos (-A) - Complex.sin A * Complex.sin (-A) := congrArg (fun t : ℂ => Complex.cos A * t - Complex.sin A * Complex.sin (-A)) s1.symm
    _ = Complex.cos (A + -A) := by exact (Parley.Items.Stdlib.Trigonometry.thm_cos_add (a := A) (b := -A)).symm
    _ = (Real.cos (0 : ℝ) : ℂ) := by (have hyp := congrArg (fun t : ℂ => Complex.cos t) s3; push_cast at hyp ⊢; exact_mod_cast hyp)
    _ = 1 := by
        have hv1 : Real.cos (0 : ℝ) = 1 := by rw [Real.cos_zero]
        have hf1 : Real.cos (0 : ℝ) = 1 := by linear_combination hv1
        exact_mod_cast hf1

end Parley.Proofs.Setmm.DoubleAngleCosine.SineSquaredPlusCosineSquared
