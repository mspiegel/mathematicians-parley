module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-define-at-a-letter-the-claim-binds.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineAtALetterTheClaimBinds.AReciprocalLaterOn

lemma a_reciprocal_later_on (K : ℤ) (hH1 : 0 < K) :
    (∀ j : ℤ, 0 ≤ j → 1 / ((K : ℚ) + (j : ℚ)) * ((K : ℚ) + (j : ℚ)) = 1) := by
  -- 1. mun:nat-plus-nat0
  have s1 : ∀ j : ℤ, 0 ≤ j → 0 < K + j := by intro j h_j; (exact (Parley.Items.Stdlib.Numbers.mun_nat_plus_nat0 (a := K) hH1 (b := j) h_j))
  -- 2. proof
  intro j hK1
  -- 2.1. instantiate j := j in line 1
  have s2_1 : 0 < K + j := by exact (s1 j hK1)
  -- 2.2. calculation
  have r20_1 : 0 < K + j := by exact s2_1
  calc 1 / ((K : ℚ) + (j : ℚ)) * ((K : ℚ) + (j : ℚ)) = 1 / ((K : ℚ) + (j : ℚ)) * ((K : ℚ) + (j : ℚ)) := rfl
    _ = 1 := by have hz1 : (K : ℚ) + (j : ℚ) ≠ 0 := (by exact_mod_cast r20_1.ne'); field

end Parley.Tests.Elaborator.ADefineAtALetterTheClaimBinds.AReciprocalLaterOn
