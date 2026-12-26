module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Divisibility.CountOfMultiples

/-! Written from tests/elaborator/a-sum-over-a-set-taken-to-the-reals.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumOverASetTakenToTheReals.ACountOfIntegersInARealBound

theorem a_count_of_integers_in_a_real_bound (x : ℤ) (hH1 : 0 < x) (d : ℤ) (hH2 : 0 < d) :
    ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}.ncard : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  -- 1. calculation
  calc ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}.ncard : ℝ) = (⌊(x : ℝ) / (d : ℝ)⌋ : ℝ) := by
        have hI : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | d ∣ m}.ncard : ℝ) = (⌊(x : ℝ) / (d : ℝ)⌋ : ℝ) := by exact_mod_cast ((Parley.Stdlib.Divisibility.CountOfMultiples.count_of_multiples (x := x) (le_of_lt hH1) (d := d) hH2))
        exact hI
    _ ≤ (x : ℝ) / (d : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_floor_below (x := (x : ℝ) / (d : ℝ)))

end Parley.Tests.Elaborator.ASumOverASetTakenToTheReals.ACountOfIntegersInARealBound
