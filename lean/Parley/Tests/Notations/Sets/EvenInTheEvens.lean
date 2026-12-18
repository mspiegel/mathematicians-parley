module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets

/-! Written from tests/notations/sets.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Sets.EvenInTheEvens

theorem even_in_the_evens :
    (4 : ℤ) ∈ {x : ℤ | 0 < x ∧ (∃ k : ℤ, x = 2 * k)} := by
  set E : Set ℤ := {x : ℤ | 0 < x ∧ (∃ k : ℤ, x = 2 * k)} with hD1
  -- 1. arithmetic
  have s1 : (4 : ℤ) = 2 * 2 := by norm_num
  -- 2. def:even n := 4, from 1
  have s2 : ∃ k : ℤ, 4 = 2 * k := ⟨(2 : ℤ), by norm_num⟩
  -- 3. def:set-builder u := 4, from D1, 2
  exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => ∃ k : ℤ, x = 2 * k)) (X := {n : ℤ | 0 < n}) (u := (4 : ℤ)))).mpr ⟨by norm_num, s2⟩

end Parley.Tests.Notations.Sets.EvenInTheEvens
