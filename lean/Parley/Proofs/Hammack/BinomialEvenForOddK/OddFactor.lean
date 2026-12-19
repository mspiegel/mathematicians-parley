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

/-! Written from proofs/hammack/binomial-even-for-odd-k.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.BinomialEvenForOddK.OddFactor

lemma odd_factor (A : ℤ) (B : ℤ) (hH3 : True ∧ ¬ (2 : ℤ) ∣ A) (hH4 : (2 : ℤ) ∣ A * B) :
    (2 : ℤ) ∣ B := by
  -- 1. obtain b: mun:odd-form, from H3
  obtain ⟨b, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := A))).mp hH3
  -- 2. obtain a: mun:even-form n := A·B, from H4
  obtain ⟨a, s2⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := A * B))).mp hH4
  -- 3. substitute A = 2b + 1 (line 1) into line 2
  have s3 : (2 * b + 1) * B = 2 * a := Eq.subst (motive := (fun t : ℤ => t * B = 2 * a)) s1 s2
  -- 4. algebra, from 3
  have s4 : B = 2 * (a - b * B) := by linear_combination s3
  -- 5. mun:even-form n := B, from 4
  exact ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := B))).mpr ⟨a - b * B, s4⟩

end Parley.Proofs.Hammack.BinomialEvenForOddK.OddFactor
