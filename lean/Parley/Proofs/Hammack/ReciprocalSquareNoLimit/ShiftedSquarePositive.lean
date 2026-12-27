module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/reciprocal-square-no-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ReciprocalSquareNoLimit.ShiftedSquarePositive

lemma shifted_square_positive (x : ℝ) (hH1 : x ∈ (Set.univ : Set ℝ) \ ({(1 : ℝ)} : Set ℝ)) :
    x ^ 2 - 2 * x + 1 > 0 := by
  -- 1. mun:remove-member u := x, Y := ℝ, a := 1, from H1
  have s1 : x ≠ 1 := by
    have hI : x ≠ 1 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (1 : ℝ)) (u := x))).mp hH1).2)
    exact hI
  -- 2. mun:square-positive x := x − 1
  have r22_1 : x - 1 ≠ 0 := fun hyp => s1 (by linarith only [hyp])
  have s2 : (x - 1) ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := x - 1) r22_1)
  -- 3. calculation
  calc x ^ 2 - 2 * x + 1 = (x - 1) ^ 2 := by ring1
    _ > 0 := s2

end Parley.Proofs.Hammack.ReciprocalSquareNoLimit.ShiftedSquarePositive
