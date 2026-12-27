module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Tests.Elaborator.ADefineAtALetterTheClaimBinds.AReciprocalLaterOn

/-! Written from tests/elaborator/a-define-at-a-letter-the-claim-binds.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineAtALetterTheClaimBinds.ADefineAtALetterTheClaimBinds

theorem a_define_at_a_letter_the_claim_binds (K : ℤ) (hH1 : 0 < K) :
    1 / ((K : ℚ) + 3) * ((K : ℚ) + 3) = 1 := by
  -- 1. lem:a-reciprocal-later-on
  have r32_1 : ∀ j : ℤ, 0 ≤ j → 0 < K + j := by intro j h_j; (exact (Parley.Items.Stdlib.Numbers.mun_nat_plus_nat0 (a := K) hH1 (b := j) h_j))
  have s1 : ∀ j : ℤ, 0 ≤ j → 1 / ((K : ℚ) + (j : ℚ)) * ((K : ℚ) + (j : ℚ)) = 1 := by exact (Parley.Tests.Elaborator.ADefineAtALetterTheClaimBinds.AReciprocalLaterOn.a_reciprocal_later_on (K := K) hH1)
  -- 2. instantiate j := 3 in line 1
  have s2 : 1 / ((K : ℚ) + 3) * ((K : ℚ) + 3) = 1 := by (have hyp := (s1 (3 : ℤ) (by norm_num)); push_cast at hyp ⊢; exact hyp)
  -- 3. restate D1, 2
  exact s2

end Parley.Tests.Elaborator.ADefineAtALetterTheClaimBinds.ADefineAtALetterTheClaimBinds
