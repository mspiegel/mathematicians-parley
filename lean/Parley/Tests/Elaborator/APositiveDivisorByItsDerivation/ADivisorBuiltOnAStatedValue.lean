module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-positive-divisor-by-its-derivation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APositiveDivisorByItsDerivation.ADivisorBuiltOnAStatedValue

theorem a_divisor_built_on_a_stated_value (f : ℤ → ℤ) (hH1 : Set.MapsTo f {n : ℤ | 0 < n} {n : ℤ | 0 < n}) (k : ℤ) (hH2 : 0 < k) :
    ((f k : ℚ) + 1) / ((f k : ℚ) + 1) = 1 := by
  -- 1. membership, from H1
  have s1 : 0 < f k := hH1 hH2
  -- 2. algebra, from 1
  have hz1 : (f k : ℚ) + 1 ≠ 0 := (by exact_mod_cast (add_pos (s1) (by norm_num)).ne'); field

end Parley.Tests.Elaborator.APositiveDivisorByItsDerivation.ADivisorBuiltOnAStatedValue
