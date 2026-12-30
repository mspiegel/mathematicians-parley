module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero

lemma an_odd_number_is_not_zero (k : ℤ) :
    2 * k + 1 ≠ 0 := by
  -- the theorem. contradiction
  intro hS
  -- 1. algebra, from S
  have s1 : 1 = 2 * -k := by linear_combination hS
  -- 2. def:divides d := 2, n := 1, from 1
  have s2 : (2 : ℤ) ∣ (1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := (1 : ℤ)))).mpr ⟨-k, s1⟩
  -- 3. arithmetic
  have s3 : ¬ (2 : ℤ) ∣ (1 : ℤ) := by norm_num
  exact s3 s2

end Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero
