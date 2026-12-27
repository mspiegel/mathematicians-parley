module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/elaborator/identity-elements/equation-either-way-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.EquationEitherWayRound.CongruentByMultiple

lemma congruent_by_multiple (a : ℤ) (b : ℤ) (n : ℤ) (hH3 : 0 < n) (t : ℤ) (hH5 : a - b = n * t) :
    a ≡ b [ZMOD n] := by
  -- 1. exhibit, from H5
  have s1 : ∃ k : ℤ, a - b = n * k := ⟨t, hH5⟩
  -- 2. def:divides, from 1
  have s2 : n ∣ a - b := ((Parley.Items.Stdlib.Divisibility.def_divides (d := n) (n := a - b))).mpr s1
  -- 3. def:congruent-mod, from 2
  exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := a) (b := b))).mpr s2

end Parley.Tests.Elaborator.IdentityElements.EquationEitherWayRound.CongruentByMultiple
