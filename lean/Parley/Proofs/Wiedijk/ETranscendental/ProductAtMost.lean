module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost

lemma product_at_most (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) (hH5 : a ≤ c) (hH6 : b ≤ d) (hH7 : b ≥ 0) (hH8 : c ≥ 0) :
    a * b ≤ c * d := by
  -- 1. calculation
  calc a * b ≤ c * b := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := a) (y := c) (c := b) hH5 hH7)
    _ = b * c := by ring1
    _ ≤ d * c := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := b) (y := d) (c := c) hH6 hH8)
    _ = c * d := by ring1

end Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost
