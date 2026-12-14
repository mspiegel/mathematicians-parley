module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from proofs/wiedijk/quartic.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Quartic.HalfRootNonzero

lemma half_root_nonzero (M : ℂ) (hH2 : M ≠ 0) (S : ℂ) (hH4 : 4 * S ^ 2 = M) :
    S ≠ 0 := by
  -- 1. contradiction
  intro hS1
  -- 1.1. algebra, from H4, S1
  have s1_1 : M = 0 := by linear_combination (-1) * hH4 + (4 * S) * hS1
  exact hH2 s1_1

end Parley.Proofs.Wiedijk.Quartic.HalfRootNonzero
