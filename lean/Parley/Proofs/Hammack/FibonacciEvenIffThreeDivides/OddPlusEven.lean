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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/hammack/fibonacci-even-iff-three-divides.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.FibonacciEvenIffThreeDivides.OddPlusEven

lemma odd_plus_even (A : ℤ) (B : ℤ) (hH3 : True ∧ ¬ (2 : ℤ) ∣ A) (hH4 : (2 : ℤ) ∣ B) :
    (True ∧ ¬ (2 : ℤ) ∣ A + B) := by
  -- 1. obtain k: mun:odd-form n := A, from H3
  obtain ⟨k, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := A))).mp hH3
  -- 2. obtain l: mun:even-form n := B, from H4
  obtain ⟨l, s2⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := B))).mp hH4
  -- 3. algebra, from 1, 2
  have s3 : A + B = 2 * (k + l) + 1 := by linear_combination s1 + s2
  -- 4. mun:odd-form n := A + B, from 3
  exact ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := A + B))).mpr ⟨k + l, s3⟩

end Parley.Proofs.Hammack.FibonacciEvenIffThreeDivides.OddPlusEven
