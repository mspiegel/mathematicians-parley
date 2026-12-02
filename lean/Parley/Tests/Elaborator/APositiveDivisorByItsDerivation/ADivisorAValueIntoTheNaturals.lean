module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-positive-divisor-by-its-derivation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APositiveDivisorByItsDerivation.ADivisorAValueIntoTheNaturals

theorem a_divisor_a_value_into_the_naturals (f : ℤ → ℤ) (hH1 : Set.MapsTo f {n : ℤ | 0 < n} {n : ℤ | 0 < n}) (k : ℤ) (hH2 : 0 < k) :
    (f k : ℚ) / (f k : ℚ) = 1 := by
  -- 1. algebra, from H1
  have hz1 : (f k : ℚ) ≠ 0 := (by exact_mod_cast (hH1 hH2).ne'); field

end Parley.Tests.Elaborator.APositiveDivisorByItsDerivation.ADivisorAValueIntoTheNaturals
