module

public import Divisibility
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/setmm/remainder-facts.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.RemainderFacts.RemainderOfSmall

theorem remainder_of_small (A : ℝ) (B : ℝ) (hH3 : B > 0) (hH4 : 0 ≤ A) (hH5 : A < B) :
    LeanBridges.Divisibility.mod A B = A := by
  -- 1. mun:quotient-nonneg x := A, y := B, from H3, H4
  have s1 : 0 ≤ A / B := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := A) (y := B) hH4 hH3)
  -- 2. algebra
  have r52_1 : B ≠ 0 := ne_of_gt (by linarith only [hH3])
  have s2 : B * (A / B) = A := by have hz1 : B ≠ 0 := r52_1; field
  -- 3. transitivity, from 2, H5
  have r56_1 : B ≠ 0 := ne_of_gt (by linarith only [hH3])
  have s3 : B * (A / B) < B := by exact Eq.trans_lt s2 hH5
  -- 4. mun:less-scaled x := A/B, y := 1, c := B, from H3, 3
  have s4 : A / B < 1 := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := A / B) (y := (1 : ℝ)) (c := B) hH3)).mpr (by simpa only [mul_one] using s3)
  -- 5. mun:floor-between x := A/B, k := 0, from 1, 4
  have r63_1 : B ≠ 0 := ne_of_gt (by linarith only [hH3])
  have s5 : ⌊A / B⌋ = 0 := ((Parley.Items.Stdlib.Numbers.mun_floor_between (x := A / B) (k := (0 : ℤ)))).mpr ⟨by simpa only [Int.cast_zero] using s1, by simpa only [zero_add, Int.cast_zero] using s4⟩
  -- 6. calculation
  have r67_1 : B > 0 := by exact hH3
  calc LeanBridges.Divisibility.mod A B = A - B * (⌊A / B⌋ : ℝ) := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_value (a := A) (b := B) r67_1)
    _ = A - B * 0 := by
        have e_w : (⌊A / B⌋ : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s5; push_cast at hyp ⊢; linear_combination hyp
        exact congrArg (fun t : ℝ => A - B * t) e_w
    _ = A := by ring1

end Parley.Proofs.Setmm.RemainderFacts.RemainderOfSmall
