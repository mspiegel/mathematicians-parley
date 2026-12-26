module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.NearFromTheLeft

lemma near_from_the_left (d : ℝ) (x : ℝ) (p : ℝ) (hH4 : abs (d - x) < p) (w : ℝ) (hH5 : w ∈ (Set.Icc d x : Set ℝ)) :
    abs (w - x) < p := by
  -- 1. mun:abs-difference-lt, from H4
  have s1 : x - p < d ∧ d < x + p := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := d) (c := x) (δ := p))).mp hH4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := d) (c := x) (δ := p))).mp hH4).2⟩
  -- 2. def:interval, from H5
  have s2 : (True ∧ d ≤ w) ∧ w ≤ x := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := d) (b := x))).mp hH5).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := d) (b := x))).mp hH5).2⟩
  -- 3. mun:abs-nonneg
  have s3 : abs (d - x) ≥ 0 := by
    have hI : abs (d - x) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (d : ℂ) - (x : ℂ))))
    exact hI
  -- 4. transitivity, from H4, 3
  have s4 : 0 < p := by exact lt_of_le_of_lt s3 hH4
  -- 5. transitivity, from 1, 2
  have s5 : x - p < w := by exact lt_of_lt_of_le s1.1 s2.1.2
  -- 6. inequalities
  have s6 : x < x + p := by linarith only [s4]
  -- 7. transitivity, from 2, 6
  have s7 : w < x + p := by exact lt_of_le_of_lt s2.2 s6
  -- 8. mun:abs-difference-lt, from 5, 7
  exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := w) (c := x) (δ := p))).mpr ⟨s5, s7⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.NearFromTheLeft
