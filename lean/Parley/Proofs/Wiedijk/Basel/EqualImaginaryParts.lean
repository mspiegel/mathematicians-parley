module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.EqualImaginaryParts

lemma equal_imaginary_parts (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (hH5 : (a : ℂ) + Complex.I * (b : ℂ) = (c : ℂ) + Complex.I * (d : ℂ)) :
    b = d := by
  -- 1. calculation
  have s1 : (a : ℂ) - Complex.I * (b : ℂ) = (c : ℂ) - Complex.I * (d : ℂ) := by
    calc (a : ℂ) - Complex.I * (b : ℂ) = (starRingEnd ℂ) ((a : ℂ) + Complex.I * (b : ℂ)) := by exact (Parley.Items.Stdlib.Numbers.mun_conj_of_parts (a := a) (b := b)).symm
      _ = (starRingEnd ℂ) ((c : ℂ) + Complex.I * (d : ℂ)) := congrArg (fun t : ℂ => (starRingEnd ℂ) t) hH5
      _ = (c : ℂ) - Complex.I * (d : ℂ) := by exact (Parley.Items.Stdlib.Numbers.mun_conj_of_parts (a := c) (b := d))
  -- 2. def:i
  have s2 : Complex.I * Complex.I = -1 := by exact Parley.Items.Stdlib.Numbers.def_i
  -- 3. algebra, from H5, 1
  have s3 : Complex.I * (b : ℂ) = Complex.I * (d : ℂ) := by linear_combination ((1 / 2 : ℂ)) * hH5 + (-(1 / 2 : ℂ)) * s1
  -- 4. calculation
  have hyp := by
    calc (b : ℂ) = -(Complex.I * Complex.I * (b : ℂ)) := by linear_combination ((b : ℂ)) * s2
      _ = -(Complex.I * (Complex.I * (b : ℂ))) := by ring1
      _ = -(Complex.I * (Complex.I * (d : ℂ))) := congrArg (fun t : ℂ => -(Complex.I * t)) s3
      _ = -(Complex.I * Complex.I * (d : ℂ)) := by ring1
      _ = (d : ℂ) := by linear_combination (-(d : ℂ)) * s2
  exact_mod_cast hyp

end Parley.Proofs.Wiedijk.Basel.EqualImaginaryParts
