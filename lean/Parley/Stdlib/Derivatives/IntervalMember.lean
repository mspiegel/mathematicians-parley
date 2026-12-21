module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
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

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.IntervalMember

theorem interval_member (x : ℝ) (a : ℝ) (δ : ℝ) (hH4 : abs (x - a) < δ) :
    x ∈ (Set.Ioo (a - δ) (a + δ) : Set ℝ) := by
  -- 1. mun:abs-difference-lt c := a, from H4
  have s1 : a - δ < x ∧ x < a + δ := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := a) (δ := δ))).mp hH4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := a) (δ := δ))).mp hH4).2⟩
  -- 2. def:open-interval a := a − δ, b := a + δ, from 1
  exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a - δ) (b := a + δ))).mpr ⟨⟨by trivial, s1.1⟩, s1.2⟩

end Parley.Stdlib.Derivatives.IntervalMember
